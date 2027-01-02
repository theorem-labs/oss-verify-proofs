(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_sub.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (7) *)
(* w5a-carry (            ): A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Z_itabA_sub.v,
  source md5                                 , mover md5                                  *)
(* reloc-w5rta c39b4a57c868fa1a8df4f6361c5355c6 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_itab_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_next.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Z_itab_sub.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.ItableModel2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_itab_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_ldefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_head.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_itabA_next.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier):
  winner A/ZG_dkit.v *)
Local Notation asegs := RtImageA.rta_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.simpl_sizes ::=
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end;
  cbn [cells_size csize length cbytes Nat.add Z.of_nat Pos.of_succ_nat Pos.succ];
  rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1;
  try match goal with |- context [length (_ ++ _)] => rewrite !length_app end; cbn [length].

Lemma not_enough_mach' : forall X u, 0 <= u ->
  it_not_enough (tx_ty X) u
  = negb ((Z.land (tx_fL X) (Z.lxor (Z.b2z (u <? 853)) 1) =? 0) && (Z.land (tx_fD X) (Z.lxor (Z.b2z (u <? 593)) 1) =? 0)).
Proof.
  intros X u Hu. unfold it_not_enough, tx_fL, tx_fD, ENOUGH_LENS, ENOUGH_DISTS. destruct (tx_ty X).
  - rewrite !Z.land_0_l. reflexivity.
  - rewrite Z.land_0_l. destruct (Z.ltb_spec u 853); destruct (Z.ltb_spec 852 u); cbn; try reflexivity; lia.
  - rewrite Z.land_0_l. destruct (Z.ltb_spec u 593); destruct (Z.ltb_spec 592 u); cbn; try reflexivity; lia.
Qed.

Section SUB.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Variable Σ : rts RT.

(* [A14] g-residue 11-11: the 1.4 registers of SUB / LEFT / USED against 1.3.1, as mkLS positions:
   l1 <-> l29 (the sub-table drop is in ra, 1.3.1 t4; t4 keeps match), l5 <-> l17 (the length cursor / drop are in a7,
   1.3.1 t0), l6 <-> l7 (low in t1, curr in t2), l25 <-> l28 (the constant 1 is in s9 from INCR0, 1.3.1 t3; 1.4 does
   not re-materialize it, and LEFT's shadow load clobbers t3) *)
Lemma itab_left : forall n X root max cnt wk tb ms (k dp lft : Z)
    x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 x31 x28 x29 x7 s32 s64 s80,
  ITL X root max PC_IT_LEFT (mkLS x28 x17 x1 x6 x10 x11 x15 x16 x5 x27 x31 x21 x22 x29 x7 s32 s64 s80) cnt wk tb ms ->
  x11 = wz lft -> x6 = wz (max - dp) -> x28 = wz dp -> x5 = wz k -> x31 = wz 1 ->
  itx_okA X -> itx_rtA RT Σ X -> 0 <= dp <= k -> k < max -> max <= 15 -> 0 < lft <= 2 ^ k -> ty16 cnt -> arr_len cnt = 16 -> max - k <= Z.of_nat n ->
  evt asegs (fun ms' => exists x5' x10' x16' x31' x21',
    let c := fst (curr_rec cnt dp max n (k - dp) lft) in
    ITL X root max PC_IT_USED (mkLS x28 x17 x1 (wz c) x10' (wz (2 ^ c)) x15 x16' x5' x27 x31' x21' x22 x29 x7 s32 s64 s80) cnt wk tb ms'
    /\ x31' = wz 1) ms.
Proof using AF.
  induction n as [|n IH]; intros until s80; intros HL E11 E6 E28 E5 E31 XO XR Rdp Rk Rmax Rlft TYC LC Rn; [lia|].
  itl_open HL; subst x11 x6 x28 x5 x31; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (TYC k) as Rck. pose proof (pow2_le15 k ltac:(lia)) as Pk.
  cbn [curr_rec]. rewrite curr_step_small' by lia. replace (k - dp + dp) with k by lia.
  replace (k <? max) with true by (symmetry; apply Z.ltb_lt; lia).
  unfold PC_IT_LEFT at 1. zs. zs. rewrite zext32_x2 by lia. zs.
  zs. zs. zs. zs. if_false.
  ld16 CNT cnt 16 (tx_Fr X + 32) k ltac:(lia).
  zs. zs. br_sgtz KL.
  -
    replace (lft - arr_get cnt k <=? 0) with true by (symmetry; apply Z.leb_le; lia). cbn [fst].
    zs. zs. rewrite sllw_1 by lia.
    apply evt_done. do 5 eexists. split; [unfold PC_IT_USED; itl_close| reflexivity].
  -
    replace (lft - arr_get cnt k <=? 0) with false by (symmetry; apply Z.leb_gt; lia). cbn [fst snd].
    zs. zs. zs. br_cases KM.
    +
      replace ((lft - arr_get cnt k) ≪ 1) with (2 * (lft - arr_get cnt k)) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
      replace (k - dp + 1) with (k + 1 - dp) by lia.
      eapply IH; [unfold PC_IT_LEFT; itl_close| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| split; assumption| exact XR| lia| lia| lia| | exact TYC| exact LC| lia].
      rewrite Z.pow_add_r by lia. change (2 ^ 1) with 2. lia.
    +
      zs. zs. rewrite sllw_1 by lia.
      replace (fst (curr_rec cnt dp max n (k - dp + 1) ((lft - arr_get cnt k) ≪ 1))) with (max - dp).
      2:{ destruct n as [|n']; cbn [curr_rec]; [cbn [fst]; lia|]. rewrite curr_step_small' by lia.
          replace (k - dp + 1 + dp <? max) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst]. lia. }
      apply evt_done. do 5 eexists. split; [unfold PC_IT_USED; itl_close| reflexivity].
Qed.

Definition PC_IT_SUB2 : Z := 0xa5c94.

Definition used_post (X : itxA) (root max : Z) (cnt wk tb : arr) (huff sym len next curr used low' c : Z) (x22 x21 : word) : machine_state -> Prop :=
  fun ms' =>
      let next' := next + 2 ^ curr in
      let used' := used + 2 ^ c in
      if it_not_enough (tx_ty X) used' then exists q', ITL X root max PC_IT_EPI q' cnt wk tb ms' /\ l10 q' = wz 1
      else exists x11' x16' x17' x21',
        ITL X root max PC_IT_TRIP (mkLS (wz root) x17' (wz low') (wz c) (wz (2 ^ c)) x11' (wz len) x16' (wz root) (wz huff) (wz 1) x21' x22
                                         (wz (il_As (tx_L X) + 1384 + 4 * next')) (wz sym) (wz used') (wz (lowx low')) (wz (2 ^ c))) cnt wk
            (arr_set tb (tx_table X + low') (code_pack c root (next' - tx_table X))) ms'.

Lemma itab_used : forall X root max cnt wk tb ms (huff sym len next curr used low' c : Z)
    x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 y28 x31 x28 x29 x7 s32 s64 s80,
  (* [A14] t3 (l28) is whatever LEFT's shadow load left there, so it is its own variable (y28), apart from x21 *)
  ITL X root max PC_IT_USED (mkLS x28 x17 x1 x6 x10 x11 x15 x16 x5 x27 x31 y28 x22 x29 x7 s32 s64 s80) cnt wk tb ms ->
  x15 = wz len -> s80 = wz (2 ^ curr) -> x29 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x27 = wz huff -> x11 = wz (2 ^ c) -> x6 = wz c ->
  x1 = wz low' -> x28 = wz root -> s32 = wz used -> x7 = wz sym -> x31 = wz 1 ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) ->
  1 <= root <= 15 -> 1 <= len <= 15 -> 0 <= curr <= 15 -> 0 <= c <= 15 -> 0 <= huff < 65536 -> 0 <= used < 65536 -> 0 <= sym < 65536 ->
  0 <= low' < 65536 -> 0 <= tx_table X <= next -> next <= 1444 -> arr_len tb = 1444 -> ty32 tb ->
  (it_not_enough (tx_ty X) (used + 2 ^ c) = false -> 0 <= tx_table X + low' < 1444) ->
  evt asegs (used_post X root max cnt wk tb huff sym len next curr used low' c x22 x21) ms.
Proof using AF.
  intros until s80; intros HL E15 E80 E29 E27 E11 E6 E1 E28 E32 E7 E31 XO XR IST0 Rroot Rlen Rcurr Rc Rhuff Rused Rsym Rlow Rtab Rroom LT TYT ENT.
  pose proof XO as XO'.
  itl_open HL; subst x15 s80 x29 x27 x11 x6 x1 x28 s32 x7 x31; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY]. itx_am AF XR.
  pose proof (ilayA_ranges haII _ _ LAY) as ((_ & A16 & A47) & _).
  pose proof (pow2_le15 c ltac:(lia)) as Pc. pose proof (pow2_le15 curr ltac:(lia)) as Pcu.
  assert (RfL : 0 <= tx_fL X <= 1) by (unfold tx_fL; destruct (tx_ty X); lia).
  assert (RfD : 0 <= tx_fD X <= 1) by (unfold tx_fD; destruct (tx_ty X); lia).
  unfold used_post. cbv zeta. rewrite (not_enough_mach' X) by lia.
  unfold PC_IT_USED at 1. zs. zs. rewrite (Z.add_comm (2 ^ c) used). zs. zs. zs. zs. zs. zs. br_cases K5.
  {
    replace (Z.land (tx_fL X) (Z.lxor (Z.b2z (used + 2 ^ c <? 853)) 1) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [andb negb].
    apply evt_done. cbv beta. eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close| reflexivity]. }
  replace (Z.land (tx_fL X) (Z.lxor (Z.b2z (used + 2 ^ c <? 853)) 1) =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [andb].
  zs. zs. zs. zs. zs. br_cases K6.
  {
    replace (Z.land (tx_fD X) (Z.lxor (Z.b2z (used + 2 ^ c <? 593)) 1) =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
    apply evt_done. cbv beta. eexists (mkLS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _). split; [unfold PC_IT_EPI; itl_close| reflexivity]. }
  replace (Z.land (tx_fD X) (Z.lxor (Z.b2z (used + 2 ^ c <? 593)) 1) =? 0) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
  specialize (ENT ltac:(rewrite not_enough_mach' by lia; rewrite K5, K6; reflexivity)).

  pose proof (isA_munch haII asegs (tx_m0 X) m _ _ _ (ist_A _ _ _ _ _ IST0) MU (W1_apart_A X XO')) as GA.
  unfold isA, isA_cells in GA. change (is_next (tx_s X)) with (tx_table X) in GA.
  zs. zs. zs. zs. if_false. zs. zs.
  zs. replace (low' ≪ 2) with (4 * low') by (rewrite Z.shiftl_mul_pow2 by lia; change (2 ^ 2) with 4; lia). zs.
  set (idx := tx_table X + low'). set (A := il_As (tx_L X) + 1384) in *.
  pose proof (TYT idx) as Rc0. pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_zlength tb 1444 ltac:(lia)) as L32.
    pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av32_zlength tb 1444
    ltac:(lia)).

  zs. zs. zs. zs. if_false.
  pose proof (u32arr_store_ok_part _ A (av32 tb 1444) idx 0 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_b0 m0 A tb 1444 idx w c Gc ltac:(lia) ltac:(lia) Rc0 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
      replace (A + 4 * idx) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_zlength (arr_set tb idx
    (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)) as L32. pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av32_zlength (arr_set tb idx
    (put_b0 (arr_get tb idx) c)) 1444 ltac:(lia)).
  pose proof (put_b0_range (arr_get tb idx) c Rc0) as Rc1.

  zs. zs. zs. zs. zs. if_false.
  pose proof (u32arr_store_ok_part _ A _ idx 1 1 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le1 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_b1 m0 A tb 1444 idx _ w root Gc ltac:(lia) ltac:(lia) Rc1 ltac:(rewrite unsigned_lit by lia; reflexivity)) as Gc';
      replace (A + 4 * idx + 1) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_zlength (arr_set tb idx
    (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)) as L32. pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av32_zlength (arr_set tb idx
    (put_b1 (put_b0 (arr_get tb idx) c) root)) 1444 ltac:(lia)).
  pose proof (put_b1_range _ root Rc1) as Rc2.

  zs. zs. zs. zs. zs. if_false.
  zs. zs. zs. rewrite zext32_x4' by lia. zs. zs. zs.
  match goal with |- context [wz (?d ≫ 2)] =>
    replace (d ≫ 2) with (next + 2 ^ curr - tx_table X) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; Z.div_mod_to_equations; lia) end.
  pose proof (u32arr_store_ok_part _ A _ idx 2 2 _ Gc ltac:(rewrite av32_length; lia) ltac:(lia) ltac:(cbn; lia) eq_refl) as SOK.
  zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      pose proof (av32_put_h1 m0 A tb 1444 idx _ w (next + 2 ^ curr - tx_table X) Gc ltac:(lia) ltac:(lia) Rc2 ltac:(rewrite unsigned_lit_wrap; apply Z.mod_mod_divide; exists 281474976710656; reflexivity)) as Gc';
      replace (A + 4 * idx + 2) with E in Gc' by lia end.
  clear Gc L32. store_done. try clear SOK. rename Gc' into Gc.
  rewrite put3_pack in Gc. clear Rc0 Rc1 Rc2.
  pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av32_zlength (arr_set tb idx
    (code_pack c root (next + 2 ^ curr - tx_table X))) 1444 ltac:(lia)) as L32. pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5P.P.Z_dview.av32_zlength (arr_set tb idx
    (code_pack c root (next + 2 ^ curr - tx_table X))) 1444 ltac:(lia)).

  zs. zs. zs. rewrite sllw_1 by lia. zs. zs. zs.
  apply evt_done. cbv beta. do 4 eexists. unfold PC_IT_TRIP. unfold lowx. replace (low' =? 4294967295) with false by (symmetry; apply Z.eqb_neq; lia).
  itl_close.
Qed.

Lemma itab_sub2 : forall X root max cnt wk tb ms (huff sym len next curr used low' : Z)
    x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 x31 x28 x29 x7 s32 s64 s80,
  ITL X root max PC_IT_SUB2 (mkLS x28 x17 x1 x6 x10 x11 x15 x16 x5 x27 x31 x21 x22 x29 x7 s32 s64 s80) cnt wk tb ms ->
  x15 = wz len -> s80 = wz (2 ^ curr) -> x29 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x27 = wz huff -> x1 = wz low' -> x28 = wz root ->
  s32 = wz used -> x7 = wz sym -> x31 = wz 1 ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) ->
  1 <= root <= 15 -> 1 <= max <= 15 -> root < len <= 15 -> 0 <= curr <= 15 -> 0 <= huff < 65536 -> 0 <= used < 65536 -> 0 <= sym < 65536 ->
  0 <= low' < 65536 -> 0 <= tx_table X <= next -> next <= 1444 -> ty16 cnt -> arr_len cnt = 16 -> arr_len tb = 1444 -> ty32 tb ->
  (it_not_enough (tx_ty X) (used + 2 ^ it_subtable_curr cnt len root max) = false -> 0 <= tx_table X + low' < 1444) ->
  evt asegs (used_post X root max cnt wk tb huff sym len next curr used low' (it_subtable_curr cnt len root max) x22 x21) ms.
Proof using AF.
  intros until s80; intros HL E15 E80 E29 E27 E1 E28 E32 E7 E31 XO XR IST0 Rroot Rmax Rlen Rcurr Rhuff Rused Rsym Rlow Rtab Rroom TYC LC LT TYT SUBOK.
  pose proof XO as XO'.
  itl_open HL; subst x15 s80 x29 x27 x1 x28 s32 x7 x31; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (pow2_le15 (len - root) ltac:(lia)) as Plr.
  rewrite it_subtable_curr_eq in * by lia.
  pose proof (curr_rec_bound cnt root max 16 (len - root) (2 ^ (len - root)) ltac:(lia) ltac:(lia) ltac:(lia)) as CB.
  unfold PC_IT_SUB2 at 1. zs. zs. rewrite sllw_1 by lia. zs. br_cases K4.
  -
    revert CB SUBOK. cbn [curr_rec]. rewrite curr_step_small' by lia. replace (len - root + root <? max) with false by (symmetry; apply Z.ltb_ge; lia). cbn [fst].
    intros CB SUBOK.
    eapply itab_used; [unfold PC_IT_USED; itl_close| reflexivity..| exact XO'| exact XR| exact IST0| | | | | | | | | | | exact LT| exact TYT| exact SUBOK]; lia.
  -
    zs. zs.
    eapply evt_cut.
    { eapply (itab_left 16); [unfold PC_IT_LEFT; itl_close| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| exact XO'| exact XR| lia| lia| lia| | exact TYC| exact LC| cbn; lia].
      pose proof (pow2_le15 len ltac:(lia)). split; [lia|]. apply Z.pow_le_mono_r; lia. }
    cbv beta. intros ms1 (x5' & x10' & x16' & x31' & x21' & HL1 & E31'). cbv zeta in HL1. replace (len - root) with (len - root) in HL1 by lia.
    eapply itab_used; [exact HL1| reflexivity..| exact E31'| exact XO'| exact XR| exact IST0| | | | | | | | | | | exact LT| exact TYT| exact SUBOK]; lia.
Qed.

Definition sub_post (X : itxA) (root max : Z) (cnt wk tb : arr) (huff sym len next curr drop low used : Z) (x22 x6 x11 x16 x17 x21 x31 x28 : word)
    : machine_state -> Prop :=
  fun ms' =>
    let mask := 2 ^ root - 1 in
    if (root <? len) && negb (Z.land huff mask =? low)
    then used_post X root max cnt wk tb huff sym len next curr used (Z.land huff mask) (it_subtable_curr cnt len root max) x22 x21 ms'
    else exists x1' x10',
        ITL X root max PC_IT_TRIP (mkLS x28 x17 x1' x6 x10' x11 (wz len) x16 (wz drop) (wz huff) x31 x21 x22
                                         (wz (il_As (tx_L X) + 1384 + 4 * next)) (wz sym) (wz used) (wz (lowx low)) (wz (2 ^ curr))) cnt wk tb ms'.

Lemma itab_sub : forall X root max cnt wk tb ms (huff sym len next curr drop low used : Z)
    x22 x5 x6 x1 x10 x11 x15 x16 x17 x27 x21 x31 x28 x29 x7 s32 s64 s80,
  ITL X root max PC_IT_NEXT (mkLS x28 x17 x1 x6 x10 x11 x15 x16 x5 x27 x31 x21 x22 x29 x7 s32 s64 s80) cnt wk tb ms ->
  x15 = wz len -> s80 = wz (2 ^ curr) -> x29 = wz (il_As (tx_L X) + 1384 + 4 * next) -> x27 = wz huff -> x5 = wz drop ->
  s64 = wz (lowx low) -> s32 = wz used -> x7 = wz sym -> x31 = wz 1 ->
  itx_okA X -> itx_rtA RT Σ X -> IST haII asegs (tx_m0 X) (tx_L X) (tx_s X) ->
  1 <= root <= 15 -> 1 <= max <= 15 -> 1 <= len <= 15 -> 0 <= curr <= 15 -> 0 <= huff < 65536 -> 0 <= used < 65536 -> 0 <= sym < 65536 ->
  (if drop =? 0 then root else drop) = root -> 0 <= drop <= 15 -> (low = 4294967295 \/ 0 <= low < 65536) ->
  0 <= tx_table X <= next -> next <= 1444 -> ty16 cnt -> arr_len cnt = 16 -> arr_len tb = 1444 -> ty32 tb ->
  (root < len -> Z.land huff (2 ^ root - 1) <> low -> it_not_enough (tx_ty X) (used + 2 ^ it_subtable_curr cnt len root max) = false ->
   0 <= tx_table X + Z.land huff (2 ^ root - 1) < 1444) ->
  evt asegs (sub_post X root max cnt wk tb huff sym len next curr drop low used x22 x6 x11 x16 x17 x21 x31 x28) ms.
Proof using AF.
  intros until s80; intros HL E15 E80 E29 E27 E5 E64 E32 E7 E31 XO XR IST0 Rroot Rmax Rlen Rcurr Rhuff Rused Rsym Hdp Rdrop Rlow Rtab Rroom TYC LC LT TYT SUBOK.
  pose proof XO as XO'.
  itl_open HL; subst x15 s80 x29 x27 x5 s64 s32 x7 x31; destruct XO as [XSPA XLO XFR XAS XWIN XSH XSF XSEPH XSA XCO ARRS LAY].
  pose proof (pow2_root_bounds root Rroot) as Pr. pose proof (land_le_r huff (2 ^ root - 1) ltac:(lia)) as Rlm.
  unfold sub_post. cbv zeta.
  unfold PC_IT_NEXT at 1. zs. br_cases K1.
  {
    replace (root <? len) with false by (symmetry; apply Z.ltb_ge; lia). cbn [andb].
    apply evt_done. do 2 eexists. unfold PC_IT_TRIP. itl_close. }
  replace (root <? len) with true by (symmetry; apply Z.ltb_lt; lia). cbn [andb].
  zs. zs. zs. zs. br_cases K2.
  {
    apply (proj1 (lowx_test (Z.land huff (2 ^ root - 1)) low ltac:(lia) Rlow)) in K2.
    replace (Z.land huff (2 ^ root - 1) =? low) with true by (symmetry; apply Z.eqb_eq; lia). cbn [negb].
    apply evt_done. do 2 eexists. unfold PC_IT_TRIP. itl_close. }
  assert (NEL : Z.land huff (2 ^ root - 1) <> low) by (intros E; apply K2, (proj2 (lowx_test (Z.land huff (2 ^ root - 1)) low ltac:(lia) Rlow)), E). clear K2.
  replace (Z.land huff (2 ^ root - 1) =? low) with false by (symmetry; apply Z.eqb_neq; lia). cbn [negb].
  specialize (SUBOK ltac:(lia) NEL).

  zs. zs. zs. br_cases K3.
  - eapply itab_sub2; [unfold PC_IT_SUB2; itl_close| reflexivity..| exact XO'| exact XR| exact IST0| | | | | | | | | | | exact TYC| exact LC| exact LT| exact TYT| exact SUBOK]; lia.
  - zs. replace drop with root by (rewrite <- Hdp; replace (drop =? 0) with false by (symmetry; apply Z.eqb_neq; lia); reflexivity).
    eapply itab_sub2; [unfold PC_IT_SUB2; itl_close| reflexivity..| exact XO'| exact XR| exact IST0| | | | | | | | | | | exact TYC| exact LC| exact LT| exact TYT| exact SUBOK]; lia.
Qed.
End SUB.
