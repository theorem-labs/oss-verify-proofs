(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                              md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                            md5                                 ; global table                    (2 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlensA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlensA.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlensA.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlensA.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 21608490a17035a156d5ab02bc6be9a4 *)
(* [comment removed for export] *)

(* Modified by Theorem Labs, 2026-12. Share the stream return and frame rules. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Contracts.Stream Require ReturnFrame.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inftrees.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ItableModel.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_ifaceA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_a_tableA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_a_lenlens1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_t_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_env.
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

Definition PC_LL2_B : Z := 0xa22f0.
Definition PC_LL2_O : Z := 0xa230c.
Definition PC_LL2_X : Z := 0xa2378.
Definition PC_LL_CALL : Z := 0xa2394.
(* [B14 build b5zr10] g-residue             Zg lenlensA re-walked at the 1.4 B code (binfl14.dis        ..       ).
   LL2 (       ) puts shadow(As + 156) in s3, loads a4 = As + 128 (slot 208) and t0 = codes (slot 88), and bits stays in
   s6 (LL2Q); the zero fill keeps 2i in a3 (1.3.1 t0); both the have >= 19 branch (bltu at        ) and the loop exit
   join at        , before 1.4's call set-up, which makes FOUR checked stores: next (st + 160), distcode (st + 128),
   lencode (st + 120) and lenbits (st + 136); have stays in s4, next in s10, hold in s7. *)
Definition PC_LL_RET : Z := 0xa241c.

Section A_LENLENS2.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition HC2 (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h5 q = wz (il_As (ix_L X) + 1384) /\ h19 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB) /\ h22 q = wz (ir_bits r)
  /\ h20 q = wz (ir_have r) /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h23 q = wz (ir_hold r) /\ h1 q = wz (ix_Fr X).

Definition HC (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h14 q = wz (il_As (ix_L X) + 128) /\ HC2 X r q.

Definition L2B (X : ictx) (r : iregs) (i : Z) (q : iscrh) : Prop :=
  h10 q = wz (ZA_ORDER + 2 * i) /\ h14 q = wz (ZA_ORDER + 2 * i) /\ h13 q = wz (2 * i) /\ h16 q = wz (i + 1) /\ h12 q = wz ZA_ORDER
  /\ HC2 X r q.

Lemma llA2_pre : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2 q ms -> LL2Q X s r q -> ix_ok X -> IΣ RT X Σ -> 0 <= is_have s <= 19 ->
  evt bsegs (fun ms' => exists q',
     if is_have s <? 19 then ILOOPk RT X (mkW s c r) Σ PC_LL2_B q' ms' /\ L2B X r (is_have s) q'
     else ILOOPk RT X (mkW s c r) Σ PC_LL_CALL q' ms' /\ HC X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS RH.
  unfold LL2Q in HQ. hred_in HQ. destruct HQ as (E1 & E5 & E20 & E26 & E23 & E10 & E12 & E22).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (RH' : - 2^31 <= is_have s < 2^31) by lia.
  zhide. unfold PC_LL2.
  zs. zs. zs. zs. if_true. zs. zs. zs. zs.
  zs. br_cases K.
  - replace (is_have s <? 19) with false by (symmetry; apply Z.ltb_ge; lia).
    apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]|]. unfold HC, HC2. hred. repeat split; try reflexivity; ireg.
  - replace (is_have s <? 19) with true by (symmetry; apply Z.ltb_lt; lia).
    zs. zs. zs. zs.
    rewrite !(Z.shiftl_mul_pow2 (is_have s) 1) by lia. change (2 ^ 1) with 2.
    apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]|].
    unfold L2B, HC2. hred. unfold ZA_ORDER. repeat split; try reflexivity; ireg.
Qed.

Lemma llA2_body : forall X s c r Σ i q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2_B q ms -> L2B X r i q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> arr_len (is_lens s) = 320 -> 0 <= i < 19 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q',
     if i + 1 =? 19
     then ILOOPk RT X (mkW (iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)) c r) Σ PC_LL2_X q' ms' /\ HC2 X r q'
     else ILOOPk RT X (mkW (iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)) c r) Σ PC_LL2_B q' ms' /\ L2B X r (i + 1) q') ms.
Proof.
  intros X s c r Σ i [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP LL Ri RPUT.
  unfold L2B, HC2 in HQ. hred_in HQ. destruct HQ as (E10 & E14 & E13 & E16 & E12 & E5 & E19 & E22 & E20 & E26 & E23 & E1).
  subst. iarm_openk HL. hred.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ll_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ll_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ll_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_llW RT X Σ XO HS)]. }
  unfold ll_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold ilens, u16arr in Gl. pose proof (av16_zlength (is_lens s) 320 ltac:(lia)) as L16; let LP := fresh "LPz" in pose proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_dview.av16_zlength (is_lens s) 320 ltac:(lia)) as LP.
  pose proof (order_lt19 i Ri) as ROR. set (od := arr_get order_a i) in *.
  zhide. unfold PC_LL2_B. unfold ZA_ORDER in *.

  zs. change (Z.lxor 146432 18446744073709551615) with 18446744073709405343. zstep. br_true.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    destruct (order_granule RT AF Σ m1 i (AM m1 MU WM) ltac:(lia)) as (b & RD & BB & SHOK) end.
  unfold ZA_ORDER in RD, SHOK.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y11 y15 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 x12 x13 x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LL2_O) fc rv mm ro)) end).
  { intros y11 y15. unfold PC_LL2_O.
    lazymatch goal with MI' : mem_inv bsegs ?m1 |- _ =>
      pose proof (order_rdA m1 i (wa (ZA_ORDER + 2 * i)) MI' ltac:(lia) eq_refl) as RD end.
    fold od in RD. unfold ZA_ORDER in RD. zs. rewrite (zx16_small od) by lia. clear RD.
    zs. replace (od ≪ 1) with (2 * od) by (rewrite Z.shiftl_mul_pow2 by lia; lia).

    zs. zstep. if_cases K; br_norm K; [clear K | exfalso; revert K; rewrite ?land_ones64_neg by lia; lia].

    zs. zs. zs. zs. zs. zs. if_false.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    st16 Gl (is_lens s) 320 (il_As (ix_L X) + 168) od 0 ltac:(reflexivity).
    clear XOS XSEP.
    assert (ARR' : iarrs (iset_lens s (arr_set (is_lens s) od 0))) by (unfold iarrs in *; ired; rewrite ?arr_len_set; exact ARR).
    clear ARR. rename ARR' into ARR.
    zs. zs. zs. zs. zs.
    destruct (Z.eqb_spec (i + 1) 19) as [E|NE].
    - replace (2 * i + 2) with 38 by lia. zstep. br_false. zs.
      apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold HC2. hred. repeat split; try reflexivity; ireg. }
      unfold iset_lens; ired. ma_close_imemk RT AF m c.
    - zstep. br_true.
      apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold L2B, HC2. hred. unfold ZA_ORDER. repeat split; try reflexivity; ireg. }
      unfold iset_lens; ired. ma_close_imemk RT AF m c. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs. zs.
    replace (Z.land (146432 + 2 * i) 7) with ((146432 + 2 * i) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma zlens_19 : forall n a, zlens n a 19 = a.
Proof. intros [|n] a; reflexivity. Qed.

Lemma llA2_loop : forall n X s c r Σ i q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2_B q ms -> L2B X r i q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> arr_len (is_lens s) = 320 -> 0 <= i < 19 -> 19 - i <= Z.of_nat n ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPk RT X (mkW (iset_lens s (zlens n (is_lens s) i)) c r) Σ PC_LL2_X q' ms' /\ HC2 X r q') ms.
Proof.
  induction n as [|n IH]; intros X s c r Σ i q ms HL HQ XO HS HP LL Ri Rn RPUT; [cbn [Z.of_nat] in Rn; lia|].
  cbn [zlens]. replace (i <? 19) with true by (symmetry; apply Z.ltb_lt; lia).
  eapply evt_cut; [exact (llA2_body X s c r Σ i q ms HL HQ XO HS HP LL Ri RPUT)|].
  intros ms1 (q1 & H1).
  destruct (Z.eqb_spec (i + 1) 19) as [E|NE].
  - rewrite E, zlens_19. apply evt_done. exists q1. exact H1.
  - destruct H1 as (H1 & HQ1).
    refine (IH X (iset_lens s (arr_set (is_lens s) (arr_get order_a i) 0)) c r Σ (i + 1) q1 ms1 H1 HQ1 XO HS _ _ _ _ RPUT).
    + exact HP.
    + cbn [is_lens iset_lens]. rewrite arr_len_set. exact LL.
    + lia.
    + rewrite Nat2Z.inj_succ in Rn. lia.
Qed.

Lemma llA2_exit : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2_X q ms -> HC2 X r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPk RT X (mkW (iset_have s 19) c r) Σ PC_LL_CALL q' ms' /\ HC X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RPUT.
  unfold HC2 in HQ. hred_in HQ. destruct HQ as (E5 & E19 & E22 & E20 & E26 & E23 & E1).
  subst. iarm_openk HL. hred.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LL2_X.
  zs. zs. if_true. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs.
  apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold HC, HC2. hred. repeat split; try reflexivity; ireg. }
  unfold iset_have; ired. ma_close_imemk RT AF m c.
Qed.

Lemma llA2_walk : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL2 q ms -> LL2Q X s r q ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> arr_len (is_lens s) = 320 -> 0 <= is_have s <= 19 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q', ILOOPk RT X (mkW (ll2 19 s) c r) Σ PC_LL_CALL q' ms' /\ HC X r q') ms.
Proof.
  intros X s c r Σ q ms HL HQ XO HS HP LL RH RPUT.
  eapply evt_cut; [exact (llA2_pre X s c r Σ q ms HL HQ XO HS RH)|]. intros ms1 (q1 & H1).
  destruct (Z.ltb_spec (is_have s) 19) as [LT|GE].
  - destruct H1 as (H1 & HQ1).
    rewrite (ll2_zlens 19 s) by (cbn; lia).
    eapply evt_cut; [exact (llA2_loop 19 X s c r Σ (is_have s) q1 ms1 H1 HQ1 XO HS HP LL ltac:(lia) ltac:(cbn; lia) RPUT)|].
    intros ms2 (q2 & H2 & HQ2).
    exact (llA2_exit X _ c r Σ q2 ms2 H2 HQ2 XO HS HP RPUT).
  - rewrite ll2_stop by lia. apply evt_done. exists q1. exact H1.
Qed.

Definition ll_pre (s : inflate_state) : inflate_state := iset_lenbits (iset_lencode (iset_distcode (iset_next s 0) (CDyn 0)) (CDyn 0)) 7.

Definition LLCALL_st (X : ictx) (r : iregs) (x6 x7 x16 x17 x25 x28 x29 x30 x31 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_LL_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (il_As (ix_L X) + 1384)) x6 x7 (ix_sp X) (wz (ix_spb X))
          (wz 0) (wz (il_As (ix_L X) + 168)) (wz 19) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) x16 x17
          (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)) (wz (ir_have r)) (wz SHB)
          (wz (ir_bits r)) (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (il_NI (ix_L X) + ir_next r)) (wz (ix_Fr X)) x28 x29 x30 x31)
     F (wz ZA_INFLATE_TABLE) fc None m (seg_rom bsegs).

Lemma llA_callpre : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL_CALL q ms -> HC X r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists x6 x7 x16 x17 x25 x28 x29 x30 x31 F (fc : fcsr0) m', ms' = LLCALL_st X r x6 x7 x16 x17 x25 x28 x29 x30 x31 F fc m'
                         /\ IMEMK X (mkW (ll_pre s) c r) m' /\ ART RT Σ m') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RPUT.
  unfold HC, HC2 in HQ. hred_in HQ. destruct HQ as (E14 & E5 & E19 & E22 & E20 & E26 & E23 & E1).
  subst. iarm_openk HL. hred.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LL_CALL.

  zs. zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.

  zs. zs. zs. zs. zs. if_true. zs.

  zs. zs. zs. zs. if_true. zs.

  zs. zs. zs. zs. if_true. zs. zs. clear XOS XSEP.

  zs. zs. zs. zs. zs. zs.
  apply evt_done. do 12 eexists. split; [reflexivity|]. split; [| exact (AM _ MU WM)].
  unfold ll_pre. unfold iset_lenbits; ired. unfold iset_lencode; ired. unfold iset_distcode; ired. unfold iset_next; ired. ma_close_imemk RT AF m c.
  all: cbn [cp_addr]; f_equal; lia.
Qed.

Definition LLRET_st (X : ictx) (r : iregs) (x25 : word) (v t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : fcsr0) (m : mem) : machine_state :=
  MS (mkR (wz PC_LL_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) t0 t1 t2 (ix_sp X) (wz (ix_spb X))
          v a1 a2 a3 a4 a5 a6 a7
          (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)) (wz (ir_have r)) (wz SHB)
          (wz (ir_bits r)) (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (il_NI (ix_L X) + ir_next r)) (wz (ix_Fr X))
          t3 t4 t5 t6)
     F (wz PC_LL_RET) fc None m (seg_rom bsegs).

Lemma llA_after : forall X s3 c r Σ x25 ret t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F (fc : fcsr0) m,
  ix_ok X -> IΣ RT X Σ -> IMEMK X (mkW s3 c r) m -> ART RT Σ m -> (is_window_blk s3 <> None -> ix_hasw X = true) ->
  (is_window_blk s3 <> None -> is_wbits s3 = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> (ret = 0 \/ ret = 1 \/ ret = -1) ->
  evt bsegs (fun ms' =>
    if negb (ret =? 0)
    then exists x10 x11 x12 x26 x29, ILOOP RT X (mkW (iset_mode s3 BAD) (icset_msg c MSG_invalid_code_lengths_set) (irset_ret r ret)) Σ PC_DISPATCH x10 x11 x12 x26 x29 ms'
    else exists q', ILOOPh RT X (mkW (iset_mode (iset_have s3 0) CODELENS) c (irset_ret r ret)) Σ PC_CODELENS q' ms' /\ CLE X (irset_ret r ret) q')
   (LLRET_st X r x25 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m).
Proof.
  intros X s3 c r Σ x25 ret t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m XO HS HMEM HA Pwin Pwbw RPUT RRET. unfold LLRET_st.
  pose proof HMEM as ((r0 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. clear Fin Fout Fput Fret Fleft.
  unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  assert (RM : 0 <= ret mod 2 ^ 64 < 2 ^ 64) by (apply Z.mod_pos_bound; lia).
  zhide. unfold PC_LL_RET.
  zs. br_cases K.
  -
    assert (R0 : ret = 0) by (destruct RRET as [R|[R|R]]; rewrite R in K; [exact R| |]; exfalso; revert K; clear; intros K; cbv in K; lia).
    subst ret. cbn [Z.eqb negb].
    zs. zs. zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
    zs. zs. zs. if_true. zs. zs. zs. zs. clear XOS XSEP. zs. zs.
    apply evt_done. eexists. split; [eapply ILOOPh_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLE. hred. ired. repeat split; try reflexivity; ireg. }
    unfold iset_mode; ired. unfold iset_have; ired. unfold irset_ret; ired. ma_close_imem RT AF m c.
  -
    assert (R1 : (ret =? 0) = false) by (apply Z.eqb_neq; intros R; rewrite R in K; apply K; reflexivity). rewrite R1. cbn [negb].
    zs. zs. zs. zs. zs. zs. zs. if_true. zs. zs. zs. zs.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. zs. clear SEPNO XSEP.
    zs. zs. zs. if_true. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs. clear XOS XSEP. zs. zs. zs.
    apply evt_done. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    unfold iset_mode; ired. unfold irset_ret; ired. ma_close_imem RT AF m c.
Qed.

Section LLcall.
Variable flush : Z.
Hypothesis CLCORE : codelens_coreG RT flush.
Hypothesis ITAB : inflate_table_cpsA RT.

Local Ltac ul2 := unfold ZA_ITAB_STACK, RT_STACK, STACK_WIN, USTACK_TOP in *; lia.

Lemma llA_call : forall X s c r Σ PMc x6 x7 x16 x17 x25 x28 x29 x30 x31 F (fc : fcsr0) m ret tbl nxt lb wk,
  vmgrow_stable PMc -> mat_stable PMc -> ix_ok X -> IΣ RT X Σ ->
  IMEMK X (mkW (ll_pre s) c r) m -> ART RT Σ m -> 0 <= rt_credit RT Σ ->
  (is_window_blk s <> None -> ix_hasw X = true) ->
  (is_window_blk s <> None -> is_wbits s = ix_wb X) ->   (* [N4a] *)
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  inflate_table CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) = (ret, tbl, nxt, lb, wk) ->
  it_safe CODES (is_lens s) 0 19 (is_codes s) 0 7 (is_work s) = true -> ATY s -> (forall i, 0 <= i < 19 -> arr_get (is_lens s) i <= 15) ->
  cps bsegs (ASTA RT Σ PMc (eq (LLCALL_st X r x6 x7 x16 x17 x25 x28 x29 x30 x31 F fc m)))
    (fun cf => exists Σ1, za_same RT Σ Σ1 0 /\ ASTA RT Σ1 PMc (fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' (fc' : fcsr0) m',
         ms' = LLRET_st X r x25 (wz (ret mod 2 ^ 64)) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m'
         /\ IMEMK X (mkW (ll_tab s tbl nxt lb wk) c r) m' /\ ART RT Σ1 m') cf).
Proof.
  intros X s c r Σ PMc x6 x7 x16 x17 x25 x28 x29 x30 x31 F fc m ret tbl nxt lb wk FDO MST XO HS HMEM HA CR Pwin Pwbw RPUT EIT SAFE HAT HL15 T cf Hcf Hk.
  pose proof HMEM as (_ & _ & _ & STK & [ZS ST] & ZSH & _ & _ & MI & _). cbn [w_s w_c w_r] in *.
  pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as (As0 & As16 & AsLO & INs). pose proof (xo_lay _ XO) as (S0 & S8 & SLO & _).
  pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; clear - XSt; ul2).
  assert (ER : it_result CODES false 0 19 (ll_pre s) = (ret, ll_tab s tbl nxt lb wk)).
  { unfold it_result, ll_pre. cbn [it_bits_get it_bits_set is_lens is_codes is_next is_work is_lenbits iset_lencode iset_distcode iset_next iset_lenbits].
    rewrite EIT. unfold ll_tab, it_bits_set.
    cbv [iset_work iset_lenbits iset_next iset_lencode iset_distcode iset_codes
      is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext is_window is_window_blk
      is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits is_ncode is_nlen is_ndist is_have is_next
      is_lens is_work is_codes is_sane is_back is_was is_self_blk]. reflexivity. }
  eapply (cps_realizes bsegs _ _ T cf).
  { apply (ITAB Σ PMc (wz PC_LL_RET) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (wz (il_As (ix_L X) + 1384)) x6 x7 (ix_sp X) (wz (ix_spb X))
             (wz 0) (wz (il_As (ix_L X) + 168)) (wz 19) (wz (il_As (ix_L X) + 160)) (wz (il_As (ix_L X) + 136)) (wz (il_As (ix_L X) + 808)) x16 x17
             (wz (il_S (ix_L X))) (wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)) (wz (ir_have r)) (wz SHB)
             (wz (ir_bits r)) (wz (ir_hold r)) (wz (shad (ix_Fr X))) x25 (wz (il_NI (ix_L X) + ir_next r)) (wz (ix_Fr X)) x28 x29 x30 x31 F fc m
             (ix_L X) (ll_pre s) CODES false 0 19 (ix_lo X) FDO MST (xo_tp _ XO) eq_refl ltac:(f_equal; lia) eq_refl eq_refl eq_refl eq_refl ST);
      rewrite ?EUB.
    - apply (ienvA_of_ix RT X Σ m (ll_pre s) XO HS HA MI STK ZSH); [exact Pwin| exact Pwbw].   (* [N4a] *)
    - clear - XSt. ul2.
    - unfold ZA_ITAB_COST. exact CR.
    - unfold ilay_below. cbn [is_window_blk ll_pre iset_lenbits iset_lencode iset_distcode iset_next].
      split; [clear - XSt; ul2|]. split; [clear - AsLO; lia|]. split; [| split; [exact SLO| clear - XSt; lia]].
      intros NE. pose proof (xo_win _ XO (Pwin NE)) as (_ & _ & W & _). unfold iwsz; cbn [is_wbits ll_pre iset_lenbits iset_lencode iset_distcode iset_next]; rewrite (Pwbw NE); exact W.   (* [N4a] *)
    - lia. - lia. - lia.
    - cbn. lia.
    - cbn. lia.
    - cbn [it_bits_get is_lens is_codes is_next is_work is_lenbits ll_pre iset_lencode iset_distcode iset_next iset_lenbits]. exact SAFE.
    - (* [B14] the 1.4 B iface's lext obligation (       Z_infl_ifaceA, as ASan 1.4): a CODES table of 19 lengths, lenbits 7 *)
      split; [| split]; [intros E; discriminate E | intros _ | intros _];
        cbn [it_bits_get is_lenbits ll_pre iset_lencode iset_distcode iset_next iset_lenbits]; lia.
    - exact HAT.
    - cbn [is_lens ll_pre iset_lencode iset_distcode iset_next iset_lenbits]. intros i Hi. rewrite Z.add_0_l. exact (HL15 i Hi). }
  { exact Hcf. }
  intros cf2 (Σ1 & Hc2 & SAME). apply Hk. exists Σ1. split; [exact SAME|].
  apply (ASTA_conseq RT Σ1 _ _ _ cf2 Hc2). intros ms' (v & m' & RS & Returned).
  ReturnFrame.shadow_return Returned.
  destruct Returned as (RA & PRES & Table).
  rewrite EUB in RA, PRES. ReturnFrame.read_table Table ER. destruct Table as [EV ST'].
  destruct RS as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F' & fc' & ->).
  destruct (IMEMK_after_call RT AF X Σ Σ1 (ll_pre s) (ll_tab s tbl nxt lb wk) c r m m' XO HS HA HMEM RA PRES ST' RPUT) as [HM' HA'].
  exists t0, t1, t2, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, F', fc', m'.
  split; [| split; [exact HM'| exact HA']].
  unfold LLRET_st. rewrite EV. rewrite (ret_pc_even PC_LL_RET) by (unfold PC_LL_RET; lia). reflexivity.
Qed.

Lemma lenlensA_core : lenlens_coreG RT flush.
Proof.
  intros X [s c r] Σ PMc q ms0 FDO MST EF HL HE XO HS HW HA HP HM CR. cbn [w_s w_c w_r] in *.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  rewrite HM in HMF. unfold MF in HMF. cbn in HMF. destruct HMF as (HCm & Hb8 & Hnc & Hnl & Hnd & Hh & HLs).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & _).
  assert (LL : arr_len (is_lens s) = 320) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & _); exact L).
  assert (HIN1 : arr_len (ic_input c) < 2^31) by (rewrite Pin; exact Pin1).
  pose proof (Zg_infl_c_kit.DREGSg_of_REGS c r HREGS HIN1) as DR.
  pose proof (put_rangeG X (mkW s c r) HW HP) as RPUT. cbn [w_r] in RPUT.
  rewrite arm_LENLENS_eq.
  intros T cf Hcf Hk.

  pose proof (llA_setup RT AF X s c r Σ q ms0 HL HE XO HS HP Hh (proj2 Hnc)) as W0.
  to_cps RT AF W0 cf Hcf Σ MST. intros cf0 Hc0. destruct (ASTA_unpack RT Σ _ _ cf0 Hc0) as (ms1 & (q1 & H1 & HQ1) & Hc0'). clear Hc0.
  pose proof (llA1_loop RT AF 19 X s c r Σ q1 ms1 H1 HQ1 XO HS DR Rin HP HM LL Hh (proj2 Hnc) ltac:(cbn; lia) RPUT) as W1.
  to_cps RT AF W1 cf0 Hc0' Σ MST. intros cf1 Hc1. destruct (ASTA_unpack RT Σ _ _ cf1 Hc1) as (ms2 & H2 & Hc1'). clear Hc1.
  pose proof (lenlens_facts s c r HW HA HM) as [_ F].
  pose proof (WINV_lenlens_okb s c r HW HA HM) as OKB. unfold lenlens_okb in OKB. cbn [w_s] in OKB.
  pose proof (lenlens_next_WINV s c r HW HA HM) as NXW. unfold lenlens_next in NXW.
  revert Hk. destruct (lenlens_while1 19 (mkW s c r)) as [[] [s1 c1 r1] | w' | rc w']; cbn [LL1POST w_s w_r] in H2; intros Hk.
  2:{ apply Hk. exists Σ. split; [split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [reflexivity| split; [lia| exact (fun _ h => h)]]]]]|].
      apply (ASTA_conseq RT Σ _ _ _ cf1 Hc1'). intros ms' <-. cbn [IPOST wof]. exact H2. }
  2:{ destruct H2. }
  destruct H2 as ((q2 & HL2 & HQ2) & HP1 & Hh1 & HM1).
  destruct F as (-> & lens19 & EL2 & HL19 & HLs19 & HT19 & HC1 & HR1 & HCm1 & Hb1 & Hnl1 & Hnd1 & HWF1 & HWB1 & HA1).
  apply andb_prop in OKB. destruct OKB as [_ OKB]. apply ll_call_ok_sound in OKB. destruct OKB as (CL15 & SAFE & _).
  assert (LL1 : arr_len (is_lens s1) = 320) by (destruct HC1 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & L & _); exact L).
  pose proof HR1 as (Rn1 & Rh1 & Rnh1 & Rp1 & Rl1 & Rpl1 & _).
  pose proof HP1 as (_ & Pwb1 & _ & _ & _ & Pwin1 & Pin' & _ & Pout' & _ & Pisr1 & _).   (* [N4a] Pwb1 *)
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush Z_infl_defs.ix_wb] in Pwin1, Pin', Pout', Pisr1, Pwb1.
  assert (RPUT1 : 0 <= ir_put r1 <= Z.of_nat (length (ix_rest0 X))) by (rewrite <- Pout; lia).

  pose proof (llA2_walk X s1 c r1 Σ q2 ms2 HL2 HQ2 XO HS HP1 LL1 Hh1 RPUT1) as W2.
  to_cps RT AF W2 cf1 Hc1' Σ MST. intros cf2 Hc2. destruct (ASTA_unpack RT Σ _ _ cf2 Hc2) as (ms3 & (q3 & H3 & HQ3) & Hc2'). clear Hc2.
  revert Hk. unfold ll_fin. rewrite EL2 in H3, CL15, SAFE, NXW |- *. cbv zeta in NXW.
  cbn [is_lens is_codes is_work iset_have iset_lens] in CL15, SAFE, NXW |- *.
  destruct (inflate_table CODES lens19 0 19 (is_codes s1) 0 7 (is_work s1)) as [[[[ret tbl] nxt] lb] wk] eqn:EIT. cbv zeta. intros Hk.
  assert (Pf1 : Zg_infl_defs.FLW (is_wrap s1) (is_flags s1) (is_check s1)).   (* [N4a] FLW *)
  { destruct HP1 as (_ & _ & _ & Pfl1 & _). cbn [w_s w_r] in Pfl1. destruct Pfl1 as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM1 in E; discriminate E. }
  assert (HPA : PATG X (mkW (iset_have (iset_lens s1 lens19) 19) c r1)).
  { eapply PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf1| left; exact Pf1] | cbn [is_mode iset_have iset_lens]; rewrite HM1; unfold LENLENS, FLAGS, HCRC; lia| reflexivity..| |exact Pisr1| bk_keep].
    cbn [is_mode iset_have iset_lens]. rewrite HM1. reflexivity. }
  assert (HAA : ATY (iset_have (iset_lens s1 lens19) 19)).
  { unfold ATY. cbn [is_lens is_work is_codes iset_have iset_lens]. split; [exact HT19| destruct HA1 as [_ H]; exact H]. }

  pose proof (llA_callpre X (iset_have (iset_lens s1 lens19) 19) c r1 Σ q3 ms3 H3 HQ3 XO HS HPA RPUT1) as W3.
  to_cps RT AF W3 cf2 Hc2' Σ MST. intros cf3 Hc3.
  destruct (ASTA_unpack RT Σ _ _ cf3 Hc3) as (ms4 & (y6 & y7 & y16 & y17 & y25 & y28 & y29 & y30 & y31 & F4 & fc4 & m4 & -> & HM4 & HA4) & Hc3'). clear Hc3.

  pose proof (inflate_table_ret _ _ _ _ _ _ _ _ _ _ _ _ _ EIT) as RRET.
  apply (llA_call X (iset_have (iset_lens s1 lens19) 19) c r1 Σ PMc y6 y7 y16 y17 y25 y28 y29 y30 y31 F4 fc4 m4 ret tbl nxt lb wk FDO MST XO HS HM4 HA4 ltac:(lia)
           ltac:(cbn [is_window_blk iset_have iset_lens]; exact Pwin1) (fun _ => Pwb1) RPUT1 ltac:(cbn [is_lens is_codes is_work iset_have iset_lens]; exact EIT)   (* [N4a] *)
           ltac:(cbn [is_lens is_codes is_work iset_have iset_lens]; exact SAFE) HAA ltac:(cbn [is_lens iset_have iset_lens]; exact CL15) T cf3 Hc3').
  intros cf4 (Σ1 & SAME & Hc4).
  destruct (ASTA_unpack RT Σ1 _ _ cf4 Hc4) as (ms5 & (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & F5 & fc5 & m5 & -> & HM5 & HA5) & Hc4'). clear Hc4.
  pose proof (IΣ_same RT X Σ Σ1 _ HS SAME) as HS1. pose proof SAME as (_ & _ & _ & CR1).

  pose proof (llA_after X (ll_tab (iset_have (iset_lens s1 lens19) 19) tbl nxt lb wk) c r1 Σ1 y25 ret t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F5 fc5 m5
                XO HS1 HM5 HA5 ltac:(cbn [is_window_blk ll_tab iset_work iset_lenbits iset_next iset_lencode iset_codes iset_have iset_lens]; exact Pwin1) (fun _ => Pwb1) RPUT1 RRET) as W5.   (* [N4a] *)
  to_cps RT AF W5 cf4 Hc4' Σ1 MST. intros cf5 Hc5. destruct (ASTA_unpack RT Σ1 _ _ cf5 Hc5) as (ms6 & H6 & Hc5'). clear Hc5.
  destruct (Z.eqb_spec ret 0) as [R0|R1]; cbn [negb] in H6 |- *.
  -
    destruct H6 as (q6 & HL6 & HQ6).
    specialize (NXW _ eq_refl). destruct NXW as (HW2 & HA2 & HM2).
    assert (HP2 : PATG X (mkW (ll_s2 (ll_tab (iset_have (iset_lens s1 lens19) 19) tbl nxt lb wk)) c (irset_ret r1 ret))).
    { unfold ll_s2, ll_tab. eapply PATG_step; [exact HPA| reflexivity| reflexivity| reflexivity| exact Pf1 | cbn [is_mode iset_mode iset_have]; unfold CODELENS, FLAGS, HCRC; lia| reflexivity..| exact Pisr1| bk_keep]. }
    apply (CLCORE X _ Σ1 PMc q6 ms6 FDO MST EF HL6 HQ6 XO HS1 HW2 HA2 HP2 HM2 ltac:(lia) T cf5 Hc5').
    intros cf6 (Σ2 & SAME2 & Hc6). apply Hk. exists Σ2. split; [| exact Hc6].
    pose proof (za_same_trans RT _ _ _ _ _ SAME SAME2) as S3. eapply (za_same_le RT); [exact S3| lia].
  -
    apply Hk. exists Σ1. split; [eapply (za_same_le RT); [exact SAME| lia]|].
    apply (ASTA_conseq RT Σ1 _ _ _ cf5 Hc5'). intros ms' <-. cbn [negb IPOST wof]. split; [exact H6|].
    unfold ll_tab. eapply PATG_step; [exact HPA| reflexivity| reflexivity| reflexivity| exact Pf1 | cbn [is_mode iset_mode]; unfold BAD, FLAGS, HCRC; lia| reflexivity..| exact Pisr1| bk_keep].
Qed.

Lemma arm_LENLENS_okG : arm_cpsg RT flush LENLENS PC_LENLENS (arm_LENLENS ivar_ref flush) 0.
Proof.
  intros X [s c r] Σ PMc x11 x12 ms0 FDO MST EF HL XO HS HW HT HP HM CR T cf Hcf Hk. cbn [w_s w_c w_r] in *.
  destruct (ILOOPh_of_ILOOP RT X _ Σ _ _ _ _ _ _ ms0 HL) as (q & HK & _ & _ & _ & _ & _ & HH). cbn [w_r] in HH.
  pose proof HW as (_ & _ & HMF & _). cbn [w_s w_c w_r] in HMF. rewrite HM in HMF. unfold MF in HMF. cbn in HMF.
  destruct HMF as (_ & _ & Hnc & _ & _ & Hh & _).
  pose proof (llA_entry RT AF X s c r Σ q ms0 HK HH XO HS HP ltac:(lia)) as W.
  to_cps RT AF W cf Hcf Σ MST. intros cf0 Hc0. destruct (ASTA_unpack RT Σ _ _ cf0 Hc0) as (ms1 & (q1 & H1 & HE1) & Hc0'). clear Hc0.
  exact (lenlensA_core X (mkW s c r) Σ PMc q1 ms1 FDO MST EF H1 HE1 XO HS HW HT HP HM CR T cf0 Hc0' Hk).
Qed.
End LLcall.
End A_LENLENS2.
