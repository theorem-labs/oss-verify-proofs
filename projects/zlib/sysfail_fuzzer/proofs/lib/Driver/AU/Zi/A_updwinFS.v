(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma nshz_al : forall P len, P mod 8 = 0 -> 0 <= P -> len mod 8 = 0 -> 0 < len -> nshz P len = Z.to_nat (len / 8).
Proof.
  intros P len HP HP0 HL HL0. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  f_equal. Z.div_mod_to_equations. lia.
Qed.

Lemma nshz_S68 : forall S, S mod 8 = 0 -> 0 <= S -> nshz (S + 68) 28 = 4%nat.
Proof.
  intros S H0 H1. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace ((S + 68 + 28 - 1) / 8 - (S + 68) / 8 + 1) with 4 by (Z.div_mod_to_equations; lia). reflexivity.
Qed.

Lemma shr3_off : forall P k, P mod 8 = 0 -> 0 <= P -> 0 <= k -> Z.shiftr (P + 8 * k) 3 = Z.shiftr P 3 + k.
Proof. intros P k HP HP0 Hk. exact (shr3_add P k HP HP0 Hk). Qed.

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
Lemma rw_cells_reshape : forall m A cs1 cs2, rw_cells psegsAUS m A cs1 -> cells_bytes cs2 = cells_bytes cs1 ->
  cells_size cs2 = cells_size cs1 -> cells_wf cs2 -> rw_cells psegsAUS m A cs2.
Proof.
  intros m A cs1 cs2 [[W1 B1] WR] EB ES W2. split; [split; [exact W2| rewrite EB; exact B1]| rewrite ES; exact WR].
Qed.

Lemma rw_cells_eq_onA : forall (m m' : word -> option byte) A cs,
  rw_cells psegsAUS m A cs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m' x = m x) ->
  rw_cells psegsAUS m' A cs.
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

Lemma rt_cellsA_eq_on : forall (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m ->
  (forall x : word, AddrAUS.img_lo <= bv_unsigned x < AddrAUS.img_hi -> m' x = m x) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros m m' (SB & UA & UG & RT & LY) NI.
  set (Fo := [(0, AddrAUS.img_lo); (AddrAUS.img_hi, 2 ^ 64)]).
  assert (Hag : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out Fo m m').
  { intros x Hx. apply NI. pose proof (bv_unsigned_in_range 64 x) as HB. unfold bv_modulus in HB.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HB.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges Fo] in Hx. lia. }
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
  split; [|split; [|split; [|split]]].
  - destruct SB as [G V]. split; eapply rw_cells_eq_onA; [exact G | | exact V | ];
      intros x Hx; apply NI; cbn [cells_size csize] in Hx; unfold A_SHGOT, A_SHVAR in *; lia.
  - unfold uar_on in *. eapply rw_cells_eq_onA; [exact UA|].
    intros x Hx; apply NI; cbn [cells_size csize] in Hx; unfold A_UAR in *; lia.
  - eapply rw_cells_eq_onA; [exact UG|].
    intros x Hx; apply NI; cbn [cells_size csize] in Hx;
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.A_UARGOT in *; lia.
  - destruct RT as (R1 & R2 & R3 & R4). unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_asan_mem.
    repeat split; (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.cell_agree_out; [exact Hag | | | | eassumption]);
      try (intros x Hx Hin; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges Fo] in Hin; lia); cbn; lia.
  - destruct LY as [L1 L2]. split; eapply rw_cells_eq_onA; [exact L1 | | exact L2 | ];
      intros x Hx; apply NI; cbn [cells_size csize] in Hx; lia.
Qed.

Lemma munch1_agree : forall a b (m m' : word -> option byte),
  munch [(a, b)] m m' -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.agree_out [(a, b - a)] m m'.
Proof.
  intros a b m m' H x Hx. apply H. cbn [outside]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.in_franges] in Hx.
  split; [lia| exact I].
Qed.

Lemma rt_cellsA_munch : forall a b (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m -> munch [(a, b)] m m' -> AddrAUS.img_hi <= a ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros a b m m' RT MU HA. apply (rt_cellsA_eq_on m m' RT). intros x Hx. apply MU. cbn [outside]. split; [lia| exact I].
Qed.

Section Walk.
Context {rc : runConstT}.

Local Ltac sh_at E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; rewrite E'; clear E';
        replace (P + off) with (P + 56 + 8 * k) by lia; rewrite shr3_off by (Z.div_mod_to_equations; lia); lia).

Local Ltac sh_rd H k := A_u16.shz_rd H k.

Local Ltac sh_atS E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; rewrite E'; clear E';
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        match goal with H8 : P mod 8 = 0 |- _ => clear - H8 end; Z.div_mod_to_equations; lia).

End Walk.
