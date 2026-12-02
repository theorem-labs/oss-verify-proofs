(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                               md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                             md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlens1A.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlens1A.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlens1A.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlens1A.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 62408a0341d996671d1ec520ecf9e49d *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.ShapeAlg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.AS.AsanAcct.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.ImageA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.RzCPS.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.NodesA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.SysStep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Bytes.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.StoreFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Str_tac.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Startup_glue.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_ikit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_defs2.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_pure.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_a_dist.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.P.Z_infl_a_lenlens1.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_c_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateOkb.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_MATCH1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DISTEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_DIST.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENEXT.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LEN.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TABLE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateSafeOK3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateA_LENLENS1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_LENLENS2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.Shadow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Layout.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_cache_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.R_isPoisoned.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_vmgrow.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceV.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.RT_ifaceVI.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.D_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lift.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.I_lkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.X_atexit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.Z_bkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_tableA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_matchA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_distextA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_dist1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_distA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_lenextA.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac transport_chunks_extra m a bs n Hn Ha Hl ::= zsh_transport_store m a bs n Hn Ha Hl.
Local Ltac transport_call_extra segs W m m' MU WM ::= zsh_transport_call segs W m m' MU WM.
Local Ltac solve_load ::= first [ solve_load_base | solve_load_image | solve_load_shz ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.

Definition PC_LL1_H : Z := 0xa2188.
Definition PC_LL1_P : Z := 0xa21bc.
Definition PC_LL1_B : Z := 0xa21d8.
Definition PC_LL1_O : Z := 0xa2220.
Definition PC_LL2 : Z := 0xa22b8.

Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok bsegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write bsegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av16_zlength (arr_set a idx v) n ltac:(lia)) as LP;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

Lemma swrap32_sub : forall x k c, c = 18446744073709551616 - k -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (x + c) = x - k.
Proof.
  intros x k c -> H. rewrite (bv_swrap32_eqm _ (x - k)); [apply bv_swrap32_id; exact H|].
  replace (x + (18446744073709551616 - k) - (x - k)) with (4294967296 * 4294967296) by lia. apply Z.mod_mul. lia.
Qed.
Lemma swrap32_negadd : forall k x c, c = 18446744073709551616 - k -> - 2^31 <= x - k < 2^31 -> bv_swrap 32 (c + x) = x - k.
Proof. intros k x c -> H. rewrite Z.add_comm. apply swrap32_sub; [reflexivity| exact H]. Qed.
Lemma land_ones64_neg : forall x, - 2^63 <= x < 0 -> Z.land x 18446744073709551615 = x + 2^64.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  change (2 ^ 64) with 18446744073709551616. change (2 ^ 63) with 9223372036854775808 in H. Z.div_mod_to_equations. lia.
Qed.

Lemma land64_np : forall x, - 4294967296 <= x <= 0 -> Z.land x 18446744073709551615 = 1 -> False.
Proof.
  intros x Hx K. destruct (Z.eq_dec x 0) as [E|NE]; [rewrite E in K; discriminate K|].
  rewrite land_ones64_neg in K by lia. lia.
Qed.
Lemma zext32_x2 : forall x, 0 <= x < 4294967296 -> Z.land (x ≪ 32) 18446744073709551615 ≫ 31 = 2 * x.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2^32) with 4294967296. change (2^64) with 18446744073709551616. change (2^31) with 2147483648. Z.div_mod_to_equations. lia.
Qed.

Section A_LENLENS1.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition ll1_Q (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h5 q = wz (ir_bits r) /\ h20 q = wz (ir_have r) /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h23 q = wz (ir_hold r)
  /\ h10 q = wz (il_As (ix_L X) + 156) /\ h12 q = wz ZA_ORDER /\ h13 q = wz (-19) /\ h14 q = wz (is_have s + 1)
  /\ h15 q = wz (- is_ncode s) /\ h16 q = wz (2 * is_have s).

Lemma llA_entry : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_LENLENS q ms -> hhome X r q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> 0 <= is_have s < 2^31 ->
  evt bsegs (fun ms' => exists q', ILOOPk RT X (mkW s c r) Σ PC_LL_J q' ms' /\ LLE X s r q') ms.
Proof.
  (* [N4a]         P4 resolve: the both side's entry (its statement and frame), plus r9b's wbits link for itr_groupsA *)
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH XO HS HP RHV.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & PwbP & _).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (RHV' : - 2^31 <= is_have s < 2^31) by lia.
  zhide. unfold PC_LENLENS.
  zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs. zs.
  apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [apply IMEMK_of_IMEM; exact HMEM| exact HA]|].
  unfold LLE. hred. repeat split; ireg.
Qed.

Lemma llA_setup : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL_J q ms -> LLE X s r q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> 0 <= is_have s < is_ncode s -> is_ncode s <= 19 ->
  evt bsegs (fun ms' => exists q', ILOOPk RT X (mkW s c r) Σ PC_LL1_H q' ms' /\ ll1_Q X s r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HE XO HS HP RH RN.
  unfold LLE in HE. hred_in HE. destruct HE as (E1 & E5 & E23 & E19 & E20 & E10 & E11 & E15). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (RN' : - 2^31 <= is_ncode s < 2^31) by lia.
  zhide. unfold PC_LL_J.
  zs. zs. zs. zs. if_true. zs. zs. zs.
  zs. br_false.
  zs. zs. zs. br_false. zs. zs. zs. zs. zs. zs.
  rewrite ?unsigned_lit by lia. rewrite ?zext32_x2 by lia.
  apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]|].
  unfold ll1_Q. hred. unfold ZA_ORDER. repeat split; ireg.
Qed.

Lemma llA1_head : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL1_H q ms -> ll1_Q X s r q -> ix_ok X -> IΣ RT X Σ -> Zg_infl_c_kit.DREGSg c r ->
  (forall i, 0 <= arr_get (ic_input c) i < 256) -> PATG X (mkW s c r) -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' =>
    (exists r1 q1, NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1)
                   /\ ((r1 = r /\ 3 <= ir_bits r) \/ (r1 = pullr c r /\ 0 < ir_have r /\ ir_bits r < 3 <= ir_bits r + 8))
                   /\ ILOOPk RT X (mkW s c r1) Σ PC_LL1_B q1 ms' /\ ll1_Q X s r1 q1)
    \/ (exists r1, NEEDBITS 3 (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ r1 = pullr c r) /\ ILEAVE RT X (mkW s c r1) Σ ms')) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS DR Rin HP RPUT.
  unfold ll1_Q in HQ. hred_in HQ. destruct HQ as (E1 & E5 & E19 & E20 & E23 & E10 & E12 & E13 & E14 & E15 & E16).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. cbn [w_s w_c w_r] in *.
  destruct DR as (Rn & [Rh HAV] & Rnh & RB & RH).
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof (Rin (ir_next r)) as RBy.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  apply (id : _ -> hide _) in RH. clear Rin.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.

  pose proof (munch_refl [(ix_spb X, ix_spb X + 568)] m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (WCF : wclient [(ix_spb X, ix_spb X + 568)] (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X))
    by (intros lo hi x [E|[]] Hx; exact (wclient_Wf RT X Σ XO HS lo hi x (or_introl E) Hx)).
  assert (AM : forall m', munch [(ix_spb X, ix_spb X + 568)] m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' [(ix_spb X, ix_spb X + 568)] (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact WCF]. }
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LL1_H.
  zs. zs. br_cases K.
  -
    apply evt_done. left. eexists r, _. split; [|split; [|split]].
    + apply nb_enough. lia.
    + left. split; [reflexivity| lia].
    + eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA].
    + unfold ll1_Q. hred. repeat split; reflexivity.
  - zs. br_cases K2.
    2:{
        assert (H0 : ir_have r = 0) by lia. rewrite H0.
        zs. zs. zs. zs. zs. zs. zs. zs. if_true.
        apply evt_done. right. exists r. split; [|split].
        * apply nb_dry; lia.
        * left. reflexivity.
        * rewrite <- H0. eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)]. ma_close_imeml RT AF m c. }

    assert (H1 : 0 < ir_have r) by lia.
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    zs. zs. zs. br_true. zs.
    destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
    pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
    destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
    replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
    assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
    unfold shad in BY.
    pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                  ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
    clear Hp1 Hp2 INp.
    zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST : forall y5 y17 : word,
          evt sg Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LL1_P) fc rv mm ro)) end).
    { intros y5 y17. unfold PC_LL1_P. pose proof IN as INu. unfold iin in INu.
      pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) INu (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD. clear INu.
      zs. clear RD. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. rewrite lor8_small by lia.
      apply evt_done. left. eexists (pullr c r), _. split; [|split; [|split]].
      * apply Zg_infl_defs.nbG_pull_ok; lia.
      * right. split; [reflexivity| lia].
      * unfold hide in RH. eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| reflexivity..]| exact HA].
      * unfold hide in RH. unfold ll1_Q. hred. pullr_rw c r. repeat split; ireg. }
    zs. destruct SHOK as [G0 | (G1 & G2)].
    + rewrite G0. if_false. apply REST.
    + ifT. zs. zs.
      replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      ifT_s. apply REST.
Qed.

Definition LL2Q (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h5 q = wz (ir_bits r) /\ h20 q = wz (ir_have r) /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h23 q = wz (ir_hold r)
  /\ h10 q = wz (il_As (ix_L X) + 156) /\ h12 q = wz ZA_ORDER /\ h22 q = wz (ir_bits r).
(* [B14 build b5zr7] g-residue             1.4 B saves bits in s6 at the LL2 join (                  , new at 1.4) and
   reuses t0 inside the zero fill, so the producer steps that mv and the record carries x22 = bits. *)

Definition ll_W (X : ictx) : list ivl :=
  [(ix_spb X, ix_spb X + 568); (il_As (ix_L X), il_As (ix_L X) + 808); (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))].
Lemma wclient_llW : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ll_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO HS. pose proof HS as (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs.
  destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _). unfold ll_W.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; left; exists (il_As (ix_L X)), ZI_SIZE; rewrite LV; split; [exact (proj2 (proj2 (proj2 XAs)))| lia]|].
  apply wclient_cons; [intros x Hx; destruct INq as [INq | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)];   (* n = 0: chunk or frame slot *)
                         [right; right; left; exists q, l; rewrite LV; split; [exact INq| lia]
                         | right; right; right; left; exists fq, kq; rewrite FRS; split; [right; exact INfq| lia]]| apply wclient_nil].
Qed.

Lemma llA1_body : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL1_B q ms -> ll1_Q X s r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  arr_len (is_lens s) = 320 -> 0 <= is_have s < is_ncode s -> is_ncode s <= 19 ->
  3 <= ir_bits r <= 63 -> 0 <= ir_hold r < 2^64 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q',
     if is_ncode s - is_have s - 1 =? 0
     then ILOOPk RT X (mkW (ll_s s (ir_hold r)) c (ll_r r)) Σ PC_LL2 q' ms' /\ LL2Q X (ll_s s (ir_hold r)) (ll_r r) q'
     else ILOOPk RT X (mkW (ll_s s (ir_hold r)) c (ll_r r)) Σ PC_LL1_H q' ms' /\ ll1_Q X (ll_s s (ir_hold r)) (ll_r r) q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP LL RHV RNC RB RH RPUT.
  unfold ll1_Q in HQ. hred_in HQ. destruct HQ as (E1 & E5 & E19 & E20 & E23 & E10 & E12 & E13 & E14 & E15 & E16).
  subst. iarm_openk HL. hred.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ll_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ll_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ll_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_llW X Σ XO HS)]. }
  unfold ll_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold ilens, u16arr in Gl. pose proof (av16_zlength (is_lens s) 320 ltac:(lia)) as L16; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av16_zlength (is_lens s) 320 ltac:(lia)) as LP.
  pose proof (order_lt19 (is_have s) ltac:(lia)) as ROR. set (od := arr_get order_a (is_have s)) in *.
  assert (EV : wrap16 (BITSv (ir_hold r) 3) = Z.land (ir_hold r) 7) by (rewrite wrap16_bits3 by lia; rewrite RefInflateArmLib.land7_mod; reflexivity).
  pose proof (RefInflateArmLib.land7_range (ir_hold r)) as R7.
  assert (RHV' : - 2^31 <= is_have s + 1 < 2^31) by lia. assert (RB' : - 2^31 <= ir_bits r - 3 < 2^31) by lia.
  zhide. unfold PC_LL1_B. unfold ZA_ORDER in *.

  zs. zs. zs. zs. zs. if_false. zs. rewrite (swrap32_negadd 19) by lia. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS XSEP.

  zstep. if_cases K; br_norm K; [clear K | exfalso; eapply land64_np; [|exact K]; lia].
  zs. change (Z.lxor 146432 18446744073709551615) with 18446744073709405343. zstep. br_true.

  zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    destruct (order_granule RT AF Σ m1 (is_have s) (AM m1 MU WM) ltac:(lia)) as (b & RD & BB & SHOK) end.
  unfold ZA_ORDER in RD, SHOK.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y5 y17 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 y5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LL1_O) fc rv mm ro)) end).
  { intros y5 y17. unfold PC_LL1_O.
    lazymatch goal with MI' : mem_inv bsegs ?m1 |- _ =>
      pose proof (order_rdA m1 (is_have s) (wa (ZA_ORDER + 2 * is_have s)) MI' ltac:(lia) eq_refl) as RD end.
    fold od in RD. unfold ZA_ORDER in RD. zs. rewrite (zx16_small od) by lia. clear RD.
    zs. replace (od ≪ 1) with (2 * od) by (rewrite Z.shiftl_mul_pow2 by lia; lia).

    zs.
    zstep. if_cases K; br_norm K; [clear K | exfalso; revert K; rewrite ?land_ones64_neg by lia; lia].

    zs. zs. zs. zs. zs. zs. if_false.
    zs. zs. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    st16 Gl (is_lens s) 320 (il_As (ix_L X) + 168) od (Z.land (ir_hold r) 7) ltac:(reflexivity).
    clear XOS XSEP.
    assert (ARR' : iarrs (ll_s s (ir_hold r))) by (unfold iarrs in *; unfold ll_s; ired; rewrite ?arr_len_set; exact ARR).
    clear ARR. rename ARR' into ARR.

    zs. rewrite land_ones64_neg by lia. rewrite (swrap32_negadd (is_ncode s)) by lia. zs. zs. zs.
    destruct (Z.eqb_spec (is_ncode s - is_have s - 1) 0) as [E0|NE0].
    2:{
      zstep. if_cases K; br_norm K; [clear K | exfalso; eapply land64_np; [|exact K]; lia].
      replace (is_ncode s - is_have s - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold ll1_Q, ll_s, ll_r, ZA_ORDER. hred. ired. rewrite (wrap32_id (is_have s + 1)) by lia. repeat split; try reflexivity; ireg. }
      unfold ll_s; ired. unfold iset_lens; ired. unfold ll_r; ired. unfold irset_hold; ired. rewrite <- EV in Gl. ma_close_imemk RT AF m c. }

    replace (is_have s + 2 - is_ncode s) with 1 by lia. zstep. br_false.
    replace (is_ncode s - is_have s - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
    zs. zs. apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold LL2Q, ll_s, ll_r, ZA_ORDER. hred. ired. repeat split; try reflexivity; ireg. }
    unfold ll_s; ired. unfold iset_lens; ired. unfold ll_r; ired. unfold irset_hold; ired. rewrite <- EV in Gl. ma_close_imemk RT AF m c. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs. zs.
    replace (Z.land (146432 + 2 * is_have s) 7) with ((146432 + 2 * is_have s) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Definition LL1POST (X : ictx) (Σ : rts RT) (res : ares unit) : machine_state -> Prop :=
  match res with
  | ARun _ w1 => fun ms' => (exists q, ILOOPk RT X w1 Σ PC_LL2 q ms' /\ LL2Q X (w_s w1) (w_r w1) q)
                            /\ PATG X w1 /\ 0 <= is_have (w_s w1) <= 19 /\ is_mode (w_s w1) = LENLENS
  | ALeave w' => fun ms' => ILEAVE RT X w' Σ ms' /\ PATG X w'
  | ARet _ _ => fun _ => False
  end.

Lemma llA1_loop : forall k X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL1_H q ms -> ll1_Q X s r q -> ix_ok X -> IΣ RT X Σ -> Zg_infl_c_kit.DREGSg c r -> (forall i, 0 <= arr_get (ic_input c) i < 256) ->
  PATG X (mkW s c r) -> is_mode s = LENLENS ->
  arr_len (is_lens s) = 320 -> 0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> is_ncode s - is_have s <= Z.of_nat k ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (LL1POST X Σ (lenlens_while1 k (mkW s c r))) ms.
Proof.
  induction k as [|k IH]; intros X s c r Σ q ms HL HQ XO HS DR Rin HP HM LL RHV RNC RK RPUT; [cbn [Z.of_nat] in RK; lia|].
  rewrite lenlens_while1_S. replace (is_have s <? is_ncode s) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  eapply evt_cut; [exact (llA1_head X s c r Σ q ms HL HQ XO HS DR Rin HP RPUT)|].
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & HQ1)|(r1 & EN & HR1 & HLV)].
  2:{ rewrite EN. cbn [LL1POST]. apply evt_done. split; [exact HLV|].
      destruct HR1 as [->| ->]; [exact HP| eapply PATG_regs; [exact HP| reflexivity..]]. }
  rewrite EN.
  destruct (Zg_infl_c_kit.DREGSg_nb c r r1 3 DR Rin ltac:(lia) HR1) as (DR1 & RB3 & EI & EO & ER & EP & EL).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  pose proof (Zg_infl_c_kit.DREGSg_hold64 c r1 DR1) as RH1. pose proof DR1 as (_ & _ & _ & RB1 & _).
  assert (HP2 : PATG X (mkW (ll_s s (ir_hold r1)) c (ll_r r1))).
  { eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold ll_s; cbn [is_mode iset_have iset_lens]; rewrite HM; unfold LENLENS, FLAGS, HCRC; lia
                      | reflexivity..| |exact Pisr| bk_keep].
    unfold ll_s, ll_r. cbn [is_mode iset_have iset_lens ir_put irset_bits irset_hold]. rewrite HM. reflexivity. }
  eapply evt_cut; [exact (llA1_body X s c r1 Σ q1 ms1 HJ HQ1 XO HS HP1 LL RHV RNC ltac:(lia) RH1 ltac:(rewrite EP; lia))|].
  intros ms2 (q2 & H2).
  assert (EH' : is_have (ll_s s (ir_hold r1)) = is_have s + 1) by (unfold ll_s; cbn [is_have iset_have iset_lens]; apply wrap32_id; lia).
  assert (EN' : is_ncode (ll_s s (ir_hold r1)) = is_ncode s) by reflexivity.
  destruct (Z.eqb_spec (is_ncode s - is_have s - 1) 0) as [E0|NE0].
  -
    destruct H2 as (H2 & HQ2).
    rewrite lenlens_while1_stop by (rewrite EH', EN'; lia). cbn [LL1POST w_s w_r].
    apply evt_done. split; [exists q2; split; [exact H2| exact HQ2]|].
    split; [exact HP2|]. split; [rewrite EH'; lia| unfold ll_s; cbn [is_mode iset_have iset_lens]; exact HM].
  - destruct H2 as (H2 & HQ2).
    refine (IH X _ c _ Σ q2 ms2 H2 HQ2 XO HS (Zg_infl_c_kit.DREGSg_drop c r1 3 DR1 ltac:(lia)) Rin HP2 _ _ _ _ _ _).
    + unfold ll_s; cbn [is_mode iset_have iset_lens]; exact HM.
    + unfold ll_s. cbn [is_lens iset_have iset_lens]. rewrite arr_len_set. exact LL.
    + rewrite EH', EN'. lia.
    + rewrite EN'. exact RNC.
    + rewrite EH', EN'. lia.
    + unfold ll_r. cbn [ir_put irset_bits irset_hold]. rewrite EP. lia.
Qed.
End A_LENLENS1.
