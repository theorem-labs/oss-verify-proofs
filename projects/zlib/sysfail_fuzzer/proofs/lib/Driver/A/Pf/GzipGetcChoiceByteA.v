(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Tac Image ZBridge Walk Arr RunConst Bytes CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA ASegKitA A_flag A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Notation wz := (Z_to_bv 64).

Section Prefix.
Context {rc : runConstT}.
Variables (Q : machine_state -> Prop) (RNG : footprint) (vA : Z) (v : vmc) (P : list byte)
  (m : word -> option byte) (fr : bvmap 5 word) (fc : bv 32).
Variables ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word.
Local Notation regs x y z u file :=
  (mkR ra sp gp tp t0 t1 t2 s0 s1 x y z u a4 a5 a6 a7 s2 s3 (wz vA) s5 file s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
  (only parsing).

Local Notation pc off := (wz (AddrAS.f_dsl_step+off)).
Lemma select p :
  0<=p<2^64 ->
  VAT psegsAS m vA v -> u8ro psegsAS m (mv_prog v) P -> mem_inv psegsAS m -> u8_pre vA v P -> 0 < mv_prog_len v ->
  shz0 psegsAS m vA VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
  amem_rng vA VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) ->
  rng RNG vA VSIZE -> rng RNG (shadow_of vA) (Z.of_nat (nshz vA VSIZE)) ->
  rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
  (forall (m' : word -> option byte) (y0 y1 y2 y3 : word),
     VAT psegsAS m' vA (set_pc v (u8_pc v)) -> u8ro psegsAS m' (mv_prog v) P -> mem_inv psegsAS m' ->
     shz0 psegsAS m' vA VSIZE -> shz psegsAS m' (mv_prog v) (mv_prog_len v) ->
     munch [(vA + 16, vA + 24)] m m' -> wmono psegsAS m m' ->
     evtF psegsAS RNG Q (MS (regs y0 y1 y2 y3 (wz p)) fr
       (pc (if p=?0 then 0x5090 else if u8_val v P mod 2=?0 then 0x3490 else 0x1834)) fc None m' (seg_rom psegsAS))) ->
  evtF psegsAS RNG Q (MS (regs (wz p) a1 a2 a3 s6) fr (pc 0x1794) fc None m (seg_rom psegsAS)).
Proof.
  intros pr V PB MI PRE PLP SZV SZP RV RP FV FVS FP FPS K.
  u8_prelude vA v PRE SZV SZP RV RP FVS FPS.
  
  do 3 zstep. vsh vA 16 SV ESV. shz_rd SZV' 2. zstep. zstep. brlit.
  zstep. do 3 zstep. vsh vA 32 SV ESV. shz_rd SZV' 4. zstep. zstep. brlit.
  pose proof (munch_refl [(vA + 16, vA + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
  vat_open V. do 3 zstep.
  destruct (Z.ltb_spec (mv_pc v) (mv_frame_end v)) as [LT|GE].
  - brF_t B. clear B.
    assert (EPC : u8_pc v = mv_pc v + 1) by
      (unfold u8_pc; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    
    zstep. zstep. replace (Z.shiftr vA 3 + SHB) with SV by (unfold id in ESV; lia).
    shz_rd SZV' 0. fix0. zstep. zstep. brlit. zstep. zstep. brlit.
    do 3 zstep. zstep.
    destruct (Z.eq_dec p 0) as [->|positive].
    { if_false. zstep. change (0=?0) with true in K. cbn iota in K. rewrite EPC in K.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU. }
    brF_t nonzero. rewrite (proj2 (Z.eqb_neq p 0) positive) in K. cbn iota in K. do 3 zstep.
    u8_opnd v r LAST EPB SZU NB NBR SPB. zstep.
    assert (EU : u8_val v P = zbyte_at P (mv_pc v)) by
      (unfold u8_val; replace (mv_pc v <? mv_frame_end v) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
    rewrite EU, EPC in K.
    destruct (nth_error_in P (mv_pc v) ltac:(lia) ltac:(lia)) as (b & HB & ZB).
    pose proof (u8ro_read psegsAS _ (mv_prog v) P (mv_pc v) b (wa (mv_prog v + mv_pc v)) PB HB ltac:(lia) eq_refl) as RB.
    pose proof (bv_unsigned_in_range 8 b) as BR. unfold bv_modulus in BR. change (2 ^ Z.of_N 8) with 256 in BR.
    rewrite ZB in K. unfold id in ESV. subst SV.
    destruct (Z.eqb_spec ks 0) as [K0|KN];
      [ subst ks; zstep; brlit
      | assert (KR : 1 <= ks <= 7) by (destruct AOK as [A0|(A1 & A2)]; lia);
        rewrite (sxb_small ks) by lia;
        zstep; brF_f B; clear B; do 3 zstep;
        rewrite (lts_land7 (mv_prog v + mv_pc v) ks) by (try (destruct AOK as [A0|(A1 & A2)]); lia);
        brlit; zstep ].
    all: do 2 zstep; modk_mask b BR 2 1;
      assert (BR2 : 0 <= bv_unsigned b mod 2 < 2) by (apply Z.mod_pos_bound; lia);
      zstep; destruct (Z.eq_dec (bv_unsigned b mod 2) 0) as [zero|one];
      [ rewrite zero in *;if_false;zstep | assert (one':bv_unsigned b mod 2=1) by lia;rewrite one' in *;if_true ];
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.

  - brF_f B. clear B. zstep. zstep.
    assert (EU:u8_val v P=0) by (unfold u8_val;rewrite (proj2 (Z.ltb_ge _ _) GE);reflexivity).
    assert (EPC:set_pc v (u8_pc v)=v).
    { unfold u8_pc;rewrite (proj2 (Z.ltb_ge _ _) GE). destruct v;reflexivity. }
    rewrite EU,EPC in K. change (0 mod 2=?0) with true in K.
    destruct (Z.eq_dec p 0) as [->|pos].
    + if_false. zstep. u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
    + brF_t nz. rewrite (proj2 (Z.eqb_neq p 0) pos) in K.
      u8_close K V PB MI MU WM N81 SZV' ESV r LAST EPB SZU.
Qed.
End Prefix.
