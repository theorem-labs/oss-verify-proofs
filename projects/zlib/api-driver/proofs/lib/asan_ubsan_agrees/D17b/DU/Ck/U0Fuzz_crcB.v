(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export] *)
(* RELOCATED (from the old checksum_fuzzer ubsan target) -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law cku2du) by                                       from                                  + SPEC                                                       literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]
 *)
(* PORTED by                                  port-file        zu0      nu0 from                                        
   Addresses/idents were rewritten mechanically; see the port report. *)
(* [comment removed for export]



 *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.World Require Import Tgt_checksum_fuzzer_dsl_ubsan.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StepTac Hoare WalkTac StoreOk Frame RefMemcpyLib AgentLib SumWalkTac FuzzLib FuzzZ FuzzCk FuzzMem FuzzCrcLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Ck Require Import U0FuzzBase U0Fuzz_code U0Fuzz_crcA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  LiaFast.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.cks Require Import CkTables CkModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
(* [p04 fxgen] generic FP state instead of the pin [#[local] Existing Instance fx0.] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
#[local] Opaque ctab btab crc_byte.
Section FXG. Context {fx : FPState}.

(** registers the loop never writes: UKB ++ t0 a0 a2 *)
Definition UKBB : list reg := [2; 3; 4; 5; 10; 12]%bv.

Lemma UKBB_UKB : forall regs r, lkeeps UKBB regs r -> lkeeps UKB regs r.
Proof. intros regs r H. eapply lkeeps_incl; [|exact H]. incl_dec. Qed.

Section CRCB.
  Variables (m rom : word -> option byte) (BA : Z -> Z) (adr0 len0 : Z).
  Hypothesis Himg : img_ok m.
  Hypothesis Hrd : forall i, 0 <= i < len0 -> exists b : byte, rdn USEGS m (Z_to_bv 64 (adr0 + i)) 1 = Some [b].
  Hypothesis Hba : forall a, adr0 <= a < adr0 + len0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.FuzzMem.byte_at USEGS m a = BA a.
  Hypothesis BA_rng : forall a, 0 <= BA a < 256.
  Hypothesis Hnw : adr0 + len0 < two64.
  Hypothesis Ha0 : 0 <= adr0.

  #[local] Abbreviation WD := (Wd BA).

  Lemma WD_rng : forall a, 0 <= WD a < two32.
  Proof. intros. apply Wd_range. exact BA_rng. Qed.

  Lemma rd4 : forall a, adr0 <= a -> a + 4 <= adr0 + len0 ->
    exists bs, rdn USEGS m (Z_to_bv 64 a) 4 = Some bs /\ bytes_le_to_Z bs = bv_unsigned (Z_to_bv 64 (WD a)).
  Proof.
    intros a Ha Ha4. apply (rd4_bytes_at_v USEGS m a (WD a)); [lia | lia | |].
    - intros i Hi. destruct (Hrd (a + i - adr0) ltac:(lia)) as [b Hb]. exists b.
      replace (adr0 + (a + i - adr0)) with (a + i) in Hb by lia. exact Hb.
    - unfold Wd, wle. rewrite !Hba by lia. reflexivity.
  Qed.

  Ltac solve_kb := first [ assumption | apply lkeeps_refl | solve_lkeeps
                         | eapply lkeeps_trans; [eassumption | solve_kb] ].
  Ltac zbv := apply (f_equal (fun z : Z => Z_to_bv 64 z)); lia.
  Ltac post := repeat split; gres; rwR; first [ reflexivity | assumption | zbv | lia | solve_kb ].
  Ltac notrap F D := stepb_ft F D ltac:(zcond).

  Ltac lw_pl F D Hbs Hv :=
    chain_step;
    [ reflexivity
    | eapply step_lw; [exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ =>
          match type of Hbs with rdn _ _ (Z_to_bv 64 ?y) _ = _ => replace x with y by lia end end;
        exact Hbs
      | exact Hv ]
    | step_simpl; gres; rewrite zv_lw by apply WD_rng ].

  Ltac lw_btab F D k idx fv :=
    chain_step;
    [ reflexivity
    | eapply step_lw with (v := Z_to_bv 64 (btab k idx));
      [ exact F | reflexivity | exact D
      | gres; imm_norm; rwR; rewrite ?zv_addi; rewrite ?land_1020_6, ?land_1020_14;
        match goal with |- rdn _ _ (Z_to_bv 64 ?x) _ = _ => replace x with (BTAB + 1024 * k + 4 * idx) by (unfold BTAB; lia) end;
        apply rd_btab; [exact Himg | lia | first [apply land_255_range | apply shiftr24_low32_range] ]
      | apply btab_bs_v; [lia | first [apply land_255_range | apply shiftr24_low32_range] ] ]
    | step_simpl; gres; rewrite zv_lw by apply btab_range32; change (sx32 (btab k idx)) with fv ].

  Ltac srliR F D y Hy := stepi F D; znorm; rewrite (zv_srli y _) by exact Hy.

  (** loop-head register file *)
  Definition UBH (regs : bvmap 5 word) (x0 x1 x2 x3 x4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 x0 /\ getr regs 6 = Z_to_bv 64 x1 /\ getr regs 17 = Z_to_bv 64 x2
    /\ getr regs 16 = Z_to_bv 64 x3 /\ getr regs 15 = Z_to_bv 64 x4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0.

  Definition UB1 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 y0 /\ getr regs 6 = Z_to_bv 64 y1 /\ getr regs 17 = Z_to_bv 64 y2
    /\ getr regs 16 = Z_to_bv 64 y3 /\ getr regs 15 = Z_to_bv 64 y4 /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0
    /\ getr regs 22 = Z_to_bv 64 (BTAB + Z.land y0 255 * 2 ^ 2)
    /\ getr regs 23 = Z_to_bv 64 (BTAB + Z.land y1 255 * 2 ^ 2)
    /\ getr regs 24 = Z_to_bv 64 (BTAB + Z.land y2 255 * 2 ^ 2)
    /\ getr regs 25 = Z_to_bv 64 (BTAB + Z.land y3 255 * 2 ^ 2)
    /\ getr regs 26 = Z_to_bv 64 (BTAB + Z.land y4 255 * 2 ^ 2)
    /\ getr regs 27 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y0 6) 1020)
    /\ getr regs 1 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y1 6) 1020)
    /\ getr regs 13 = Z_to_bv 64 (BTAB + 1024 + Z.land (Z.shiftr y2 6) 1020)
    /\ getr regs 29 = Z_to_bv 64 (Z.shiftr y3 6)
    /\ getr regs 30 = Z_to_bv 64 (Z.shiftr y4 6).

  Lemma ub1 : forall regs (x0 x1 x2 x3 x4 a cnt : Z),
    UBH regs x0 x1 x2 x3 x4 a -> getr regs 7 = Z_to_bv 64 cnt -> lrng (x0, x1, x2, x3, x4) ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x134)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x1e8)) : word) m rom)
      /\ UB1 r (Z.lxor (sx32 (WD a)) x0) (Z.lxor (sx32 (WD (a + 4))) x1) (Z.lxor (sx32 (WD (a + 8))) x2)
             (Z.lxor (sx32 (WD (a + 12))) x3) (Z.lxor (sx32 (WD (a + 16))) x4) a
      /\ getr r 7 = Z_to_bv 64 (cnt - 1)
      /\ lkeeps UKBB regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 a cnt (R14 & R6 & R17 & R16 & R15 & R11 & R18 & R19 & R20 & R21 & R31 & R8 & R9 & R28) R7 HL Ha Ha20.
    cbn [lrng] in HL. destruct HL as (Hx0 & Hx1 & Hx2 & Hx3 & Hx4).
    destruct (rd4 a ltac:(lia) ltac:(lia)) as (bs0 & Hbs0 & Hv0).
    destruct (rd4 (a + 4) ltac:(lia) ltac:(lia)) as (bs1 & Hbs1 & Hv1).
    destruct (rd4 (a + 8) ltac:(lia) ltac:(lia)) as (bs2 & Hbs2 & Hv2).
    destruct (rd4 (a + 12) ltac:(lia) ltac:(lia)) as (bs3 & Hbs3 & Hv3).
    destruct (rd4 (a + 16) ltac:(lia) ltac:(lia)) as (bs4 & Hbs4 & Hv4).
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng a)) Hx0) as Hy0.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 4))) Hx1) as Hy1.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 8))) Hx2) as Hy2.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 12))) Hx3) as Hy3.
    pose proof (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 16))) Hx4) as Hy4.
    set (y0 := Z.lxor (sx32 (WD a)) x0) in *.
    set (y1 := Z.lxor (sx32 (WD (a + 4))) x1) in *.
    set (y2 := Z.lxor (sx32 (WD (a + 8))) x2) in *.
    set (y3 := Z.lxor (sx32 (WD (a + 12))) x3) in *.
    set (y4 := Z.lxor (sx32 (WD (a + 16))) x4) in *.
    eexists. split.
    - notrap F_crc32_z_x134 D_crc32_z_x134.
      stepz F_crc32_z_x138 D_crc32_z_x138. notrap F_crc32_z_x13c D_crc32_z_x13c.
      stepz F_crc32_z_x140 D_crc32_z_x140. notrap F_crc32_z_x144 D_crc32_z_x144.
      notrap F_crc32_z_x148 D_crc32_z_x148. notrap F_crc32_z_x14c D_crc32_z_x14c. notrap F_crc32_z_x150 D_crc32_z_x150.
      lw_pl F_crc32_z_x154 D_crc32_z_x154 Hbs0 Hv0.
      lw_pl F_crc32_z_x158 D_crc32_z_x158 Hbs1 Hv1.
      lw_pl F_crc32_z_x15c D_crc32_z_x15c Hbs2 Hv2.
      lw_pl F_crc32_z_x160 D_crc32_z_x160 Hbs3 Hv3.
      lw_pl F_crc32_z_x164 D_crc32_z_x164 Hbs4 Hv4.
      stepz F_crc32_z_x168 D_crc32_z_x168.
      stepz F_crc32_z_x16c D_crc32_z_x16c. fold y0.
      stepz F_crc32_z_x170 D_crc32_z_x170. fold y1.
      stepz F_crc32_z_x174 D_crc32_z_x174. fold y2.
      stepz F_crc32_z_x178 D_crc32_z_x178. fold y3.
      stepz F_crc32_z_x17c D_crc32_z_x17c. fold y4.
      stepz F_crc32_z_x180 D_crc32_z_x180. stepz F_crc32_z_x184 D_crc32_z_x184. stepz F_crc32_z_x188 D_crc32_z_x188. stepz F_crc32_z_x18c D_crc32_z_x18c. stepz F_crc32_z_x190 D_crc32_z_x190.
      srliR F_crc32_z_x194 D_crc32_z_x194 y0 Hy0. srliR F_crc32_z_x198 D_crc32_z_x198 y1 Hy1. srliR F_crc32_z_x19c D_crc32_z_x19c y2 Hy2.
      srliR F_crc32_z_x1a0 D_crc32_z_x1a0 y3 Hy3. srliR F_crc32_z_x1a4 D_crc32_z_x1a4 y4 Hy4.
      stepz F_crc32_z_x1a8 D_crc32_z_x1a8. stepz F_crc32_z_x1ac D_crc32_z_x1ac. stepz F_crc32_z_x1b0 D_crc32_z_x1b0. stepz F_crc32_z_x1b4 D_crc32_z_x1b4. stepz F_crc32_z_x1b8 D_crc32_z_x1b8.
      stepz F_crc32_z_x1bc D_crc32_z_x1bc. stepz F_crc32_z_x1c0 D_crc32_z_x1c0. stepz F_crc32_z_x1c4 D_crc32_z_x1c4.
      stepz F_crc32_z_x1c8 D_crc32_z_x1c8. stepz F_crc32_z_x1cc D_crc32_z_x1cc. stepz F_crc32_z_x1d0 D_crc32_z_x1d0. stepz F_crc32_z_x1d4 D_crc32_z_x1d4. stepz F_crc32_z_x1d8 D_crc32_z_x1d8.
      stepz F_crc32_z_x1dc D_crc32_z_x1dc. stepz F_crc32_z_x1e0 D_crc32_z_x1e0. stepz F_crc32_z_x1e4 D_crc32_z_x1e4.
      apply mst_refl.
    - unfold UB1. post.
  Qed.

  Definition L01 (y : Z) : Z := Z.lxor (bT1 y) (bT0 y).

  Definition UB2 (regs : bvmap 5 word) (y0 y1 y2 y3 y4 a : Z) : Prop :=
    getr regs 14 = Z_to_bv 64 (Z.shiftr (y0 mod two32) 24) /\ getr regs 6 = Z_to_bv 64 (Z.shiftr (y1 mod two32) 24)
    /\ getr regs 17 = Z_to_bv 64 (Z.shiftr (y2 mod two32) 24) /\ getr regs 16 = Z_to_bv 64 (Z.shiftr (y3 mod two32) 24)
    /\ getr regs 15 = Z_to_bv 64 (Z.shiftr (y4 mod two32) 24) /\ getr regs 11 = Z_to_bv 64 a
    /\ getr regs 18 = Z_to_bv 64 BTAB /\ getr regs 19 = Z_to_bv 64 (BTAB + 1024)
    /\ getr regs 20 = Z_to_bv 64 (BTAB + 2048) /\ getr regs 21 = Z_to_bv 64 (BTAB + 3072)
    /\ getr regs 31 = Z_to_bv 64 (-13) /\ getr regs 8 = Z_to_bv 64 (-17) /\ getr regs 9 = Z_to_bv 64 (-21)
    /\ getr regs 28 = Z_to_bv 64 0
    /\ getr regs 22 = Z_to_bv 64 (L01 y0) /\ getr regs 23 = Z_to_bv 64 (L01 y1) /\ getr regs 13 = Z_to_bv 64 (L01 y2)
    /\ getr regs 29 = Z_to_bv 64 (L01 y3) /\ getr regs 30 = Z_to_bv 64 (L01 y4)
    /\ getr regs 27 = Z_to_bv 64 (bT2 y0) /\ getr regs 1 = Z_to_bv 64 (bT2 y1)
    /\ getr regs 24 = Z_to_bv 64 (Z.land (Z.shiftr y2 14) 1020)
    /\ getr regs 25 = Z_to_bv 64 (Z.land (Z.shiftr y3 14) 1020)
    /\ getr regs 26 = Z_to_bv 64 (Z.land (Z.shiftr y4 14) 1020).

  Lemma ub2 : forall regs (y0 y1 y2 y3 y4 a : Z),
    UB1 regs y0 y1 y2 y3 y4 a ->
    0 <= y0 < two64 -> 0 <= y1 < two64 -> 0 <= y2 < two64 -> 0 <= y3 < two64 -> 0 <= y4 < two64 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x1e8)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x280)) : word) m rom)
      /\ UB2 r y0 y1 y2 y3 y4 a
      /\ getr r 7 = getr regs 7
      /\ lkeeps UKBB regs r.
  Proof.
    intros regs y0 y1 y2 y3 y4 a HB Hy0 Hy1 Hy2 Hy3 Hy4.
    destruct HB as (R14 & R6 & R17 & R16 & R15 & R11 & R18 & R19 & R20 & R21 & R31 & R8 & R9 & R28
                    & R22 & R23 & R24 & R25 & R26 & R27 & R1 & R13 & R29 & R30).
    eexists. split.
    - lw_btab F_crc32_z_x1e8 D_crc32_z_x1e8 0 (Z.land y4 255) (bT0 y4).
      lw_btab F_crc32_z_x1ec D_crc32_z_x1ec 1 (Z.land (Z.shiftr y0 8) 255) (bT1 y0).
      lw_btab F_crc32_z_x1f0 D_crc32_z_x1f0 0 (Z.land y0 255) (bT0 y0).
      lw_btab F_crc32_z_x1f4 D_crc32_z_x1f4 0 (Z.land y1 255) (bT0 y1).
      lw_btab F_crc32_z_x1f8 D_crc32_z_x1f8 0 (Z.land y2 255) (bT0 y2).
      lw_btab F_crc32_z_x1fc D_crc32_z_x1fc 0 (Z.land y3 255) (bT0 y3).
      lw_btab F_crc32_z_x200 D_crc32_z_x200 1 (Z.land (Z.shiftr y1 8) 255) (bT1 y1).
      lw_btab F_crc32_z_x204 D_crc32_z_x204 1 (Z.land (Z.shiftr y2 8) 255) (bT1 y2).
      stepz F_crc32_z_x208 D_crc32_z_x208. change (Z.lxor (bT1 y0) (bT0 y0)) with (L01 y0).
      srliR F_crc32_z_x20c D_crc32_z_x20c y0 Hy0.
      stepz F_crc32_z_x210 D_crc32_z_x210. change (Z.lxor (bT1 y1) (bT0 y1)) with (L01 y1).
      srliR F_crc32_z_x214 D_crc32_z_x214 y1 Hy1.
      stepz F_crc32_z_x218 D_crc32_z_x218. change (Z.lxor (bT1 y2) (bT0 y2)) with (L01 y2).
      srliR F_crc32_z_x21c D_crc32_z_x21c y2 Hy2.
      stepz F_crc32_z_x220 D_crc32_z_x220. stepz F_crc32_z_x224 D_crc32_z_x224. stepz F_crc32_z_x228 D_crc32_z_x228. stepz F_crc32_z_x22c D_crc32_z_x22c.
      stepz F_crc32_z_x230 D_crc32_z_x230. stepz F_crc32_z_x234 D_crc32_z_x234. stepz F_crc32_z_x238 D_crc32_z_x238. stepz F_crc32_z_x23c D_crc32_z_x23c.
      lw_btab F_crc32_z_x240 D_crc32_z_x240 1 (Z.land (Z.shiftr y3 8) 255) (bT1 y3).
      lw_btab F_crc32_z_x244 D_crc32_z_x244 1 (Z.land (Z.shiftr y4 8) 255) (bT1 y4).
      lw_btab F_crc32_z_x248 D_crc32_z_x248 2 (Z.land (Z.shiftr y0 16) 255) (bT2 y0).
      lw_btab F_crc32_z_x24c D_crc32_z_x24c 2 (Z.land (Z.shiftr y1 16) 255) (bT2 y1).
      stepz F_crc32_z_x250 D_crc32_z_x250. change (Z.lxor (bT1 y3) (bT0 y3)) with (L01 y3).
      srliR F_crc32_z_x254 D_crc32_z_x254 y3 Hy3.
      stepz F_crc32_z_x258 D_crc32_z_x258. change (Z.lxor (bT1 y4) (bT0 y4)) with (L01 y4).
      srliR F_crc32_z_x25c D_crc32_z_x25c y4 Hy4.
      stepz F_crc32_z_x260 D_crc32_z_x260. stepz F_crc32_z_x264 D_crc32_z_x264. stepz F_crc32_z_x268 D_crc32_z_x268. stepz F_crc32_z_x26c D_crc32_z_x26c. stepz F_crc32_z_x270 D_crc32_z_x270.
      stepz F_crc32_z_x274 D_crc32_z_x274. stepz F_crc32_z_x278 D_crc32_z_x278. stepz F_crc32_z_x27c D_crc32_z_x27c.
      apply mst_refl.
    - unfold UB2. post.
  Qed.

  Lemma ub3 : forall regs (y0 y1 y2 y3 y4 a : Z),
    UB2 regs y0 y1 y2 y3 y4 a ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x280)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x300)) : word) m rom)
      /\ UBH r (mlaneY y0) (mlaneY y1) (mlaneY y2) (mlaneY y3) (mlaneY y4) (a + 20)
      /\ getr r 7 = getr regs 7
      /\ lkeeps UKBB regs r.
  Proof.
    intros regs y0 y1 y2 y3 y4 a HB.
    destruct HB as (R14 & R6 & R17 & R16 & R15 & R11 & R18 & R19 & R20 & R21 & R31 & R8 & R9 & R28
                    & R22 & R23 & R13 & R29 & R30 & R27 & R1 & R24 & R25 & R26).
    eexists. split.
    - stepz F_crc32_z_x280 D_crc32_z_x280. stepz F_crc32_z_x284 D_crc32_z_x284. stepz F_crc32_z_x288 D_crc32_z_x288. stepz F_crc32_z_x28c D_crc32_z_x28c. stepz F_crc32_z_x290 D_crc32_z_x290.
      stepz F_crc32_z_x294 D_crc32_z_x294. stepz F_crc32_z_x298 D_crc32_z_x298. stepz F_crc32_z_x29c D_crc32_z_x29c.
      stepz F_crc32_z_x2a0 D_crc32_z_x2a0. stepz F_crc32_z_x2a4 D_crc32_z_x2a4. stepz F_crc32_z_x2a8 D_crc32_z_x2a8. stepz F_crc32_z_x2ac D_crc32_z_x2ac. stepz F_crc32_z_x2b0 D_crc32_z_x2b0.
      lw_btab F_crc32_z_x2b4 D_crc32_z_x2b4 2 (Z.land (Z.shiftr y2 16) 255) (bT2 y2).
      lw_btab F_crc32_z_x2b8 D_crc32_z_x2b8 2 (Z.land (Z.shiftr y3 16) 255) (bT2 y3).
      lw_btab F_crc32_z_x2bc D_crc32_z_x2bc 2 (Z.land (Z.shiftr y4 16) 255) (bT2 y4).
      lw_btab F_crc32_z_x2c0 D_crc32_z_x2c0 3 (Z.shiftr (y0 mod two32) 24) (bT3 y0).
      lw_btab F_crc32_z_x2c4 D_crc32_z_x2c4 3 (Z.shiftr (y1 mod two32) 24) (bT3 y1).
      lw_btab F_crc32_z_x2c8 D_crc32_z_x2c8 3 (Z.shiftr (y2 mod two32) 24) (bT3 y2).
      lw_btab F_crc32_z_x2cc D_crc32_z_x2cc 3 (Z.shiftr (y3 mod two32) 24) (bT3 y3).
      lw_btab F_crc32_z_x2d0 D_crc32_z_x2d0 3 (Z.shiftr (y4 mod two32) 24) (bT3 y4).
      stepz F_crc32_z_x2d4 D_crc32_z_x2d4. stepz F_crc32_z_x2d8 D_crc32_z_x2d8. stepz F_crc32_z_x2dc D_crc32_z_x2dc. stepz F_crc32_z_x2e0 D_crc32_z_x2e0. stepz F_crc32_z_x2e4 D_crc32_z_x2e4.
      stepz F_crc32_z_x2e8 D_crc32_z_x2e8. change (Z.lxor (Z.lxor (bT3 y0) (bT2 y0)) (L01 y0)) with (mlaneY y0).
      stepz F_crc32_z_x2ec D_crc32_z_x2ec. change (Z.lxor (Z.lxor (bT3 y1) (bT2 y1)) (L01 y1)) with (mlaneY y1).
      stepz F_crc32_z_x2f0 D_crc32_z_x2f0. change (Z.lxor (Z.lxor (bT3 y2) (bT2 y2)) (L01 y2)) with (mlaneY y2).
      stepz F_crc32_z_x2f4 D_crc32_z_x2f4. change (Z.lxor (Z.lxor (bT3 y3) (bT2 y3)) (L01 y3)) with (mlaneY y3).
      stepz F_crc32_z_x2f8 D_crc32_z_x2f8. change (Z.lxor (Z.lxor (bT3 y4) (bT2 y4)) (L01 y4)) with (mlaneY y4).
      stepz F_crc32_z_x2fc D_crc32_z_x2fc.
      apply mst_refl.
    - unfold UBH. post.
  Qed.

  Lemma ubbody : forall regs (x0 x1 x2 x3 x4 a cnt : Z),
    UBH regs x0 x1 x2 x3 x4 a -> getr regs 7 = Z_to_bv 64 cnt -> lrng (x0, x1, x2, x3, x4) ->
    adr0 <= a -> a + 20 <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x134)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x300)) : word) m rom)
      /\ UBH r (mlane x0 (WD a)) (mlane x1 (WD (a + 4))) (mlane x2 (WD (a + 8))) (mlane x3 (WD (a + 12))) (mlane x4 (WD (a + 16))) (a + 20)
      /\ getr r 7 = Z_to_bv 64 (cnt - 1)
      /\ lkeeps UKBB regs r.
  Proof.
    intros regs x0 x1 x2 x3 x4 a cnt HB R7 HL Ha Ha20.
    pose proof HL as HL'. cbn [lrng] in HL'. destruct HL' as (Hx0 & Hx1 & Hx2 & Hx3 & Hx4).
    destruct (ub1 regs x0 x1 x2 x3 x4 a cnt HB R7 HL Ha Ha20) as (r1 & M1 & HB1 & S7 & K1).
    destruct (ub2 r1 _ _ _ _ _ a HB1
                (lxor_range64 _ _ (sx32_range _ (WD_rng a)) Hx0)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 4))) Hx1)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 8))) Hx2)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 12))) Hx3)
                (lxor_range64 _ _ (sx32_range _ (WD_rng (a + 16))) Hx4)) as (r2 & M2 & HB2 & T7 & K2).
    destruct (ub3 r2 _ _ _ _ _ a HB2) as (r3 & M3 & HB3 & U7 & K3).
    exists r3. split; [|split; [|split]].
    - eapply msteps_trans; [exact M1|]. eapply msteps_trans; [exact M2 | exact M3].
    - rewrite !mlane_Y. exact HB3.
    - rewrite U7, T7. exact S7.
    - solve_kb.
  Qed.

  (** the loop: t2 = k more iterations *)
  Lemma ubloop : forall (k : nat) regs (x : lanes) (a : Z),
    (let '(x0, x1, x2, x3, x4) := x in UBH regs x0 x1 x2 x3 x4 a) -> lrng x ->
    getr regs 7 = Z_to_bv 64 (Z.of_nat k) -> (1 <= k)%nat ->
    adr0 <= a -> a + 20 * Z.of_nat k <= adr0 + len0 ->
    exists r, msteps USEGS (mkst regs ((waddr! (AddrU.f_crc32_z + 0x134)) : word) m rom) (mkst r ((waddr! (AddrU.f_crc32_z + 0x304)) : word) m rom)
      /\ (let '(x0, x1, x2, x3, x4) := mrun BA k a x in UBH r x0 x1 x2 x3 x4 (a + 20 * Z.of_nat k))
      /\ lkeeps UKBB regs r.
  Proof.
    induction k as [|k IH]; intros regs x a HB HL R7 Hk Ha Hak; [lia|].
    destruct x as [[[[x0 x1] x2] x3] x4].
    destruct (ubbody regs x0 x1 x2 x3 x4 a (Z.of_nat (S k)) HB R7 HL Ha ltac:(lia)) as (r1 & M1 & HB1 & S7 & K1).
    destruct (Nat.eq_dec k 0) as [-> | Hk'].
    - eexists. split; [|split].
      + eapply msteps_trans; [exact M1|].
        stepb_ft F_crc32_z_x300 D_crc32_z_x300 ltac:(zcond).
        apply mst_refl.
      + cbn [mrun mstep]. replace (a + 20 * Z.of_nat 1) with (a + 20) by lia. exact HB1.
      + exact K1.
    - destruct (IH r1 (mstep BA a (x0, x1, x2, x3, x4)) (a + 20)) as (r2 & M2 & HB2 & K2).
      + cbn [mstep]. exact HB1.
      + apply mstep_rng.
      + rewrite S7. zbv.
      + lia.
      + lia.
      + lia.
      + exists r2. split; [|split].
        * eapply msteps_trans; [exact M1|].
          stepb_tk F_crc32_z_x300 D_crc32_z_x300 ltac:(zcond).
          exact M2.
        * cbn [mrun]. replace (a + 20 * Z.of_nat (S k)) with (a + 20 + 20 * Z.of_nat k) by lia. exact HB2.
        * solve_kb.
  Qed.
End CRCB.
End FXG.
