(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [K504]                     the W5AR tree twin of                              md5                                  (AgentSubmission.W5AD. -> .W5AR., 18 times; by                     ). *)
(* [K504]                    (          s3, option A): the K504 sibling of Zg_infl_a_len1A.v md5                                 , by                        (names +504; ILOOPk / IMEMK / hhome -> ILOOPk504 / IMEMK504 / hhomeKJ), then hand fixes. *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_len1A.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_len1A.v, source md5
  , mover md5                                  *)
(* reloc-w5rta defa1b3828e185ee97358f33b1a0dc28 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac Asan.Lib.ImageA
  Asan.Lib.RzCPS Asan.Lib.NodesA ubsan_halts.Lib.SysStep ubsan_halts.Lib.Bytes ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac
  ubsan_halts.P.Startup_glue.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5N.P.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_infl_pure2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_c_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_a_dist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateOkb.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_MATCH1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DISTEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_DIST.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InffastMem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENEXT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LEN.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5A.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_len1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_iface504A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_k504A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.ZAllocator.
Local Notation asegs := RtImageA.rta_psegs.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure Z_infl_c_tab.
Local Notation pullr := RefInflateArmLib.pullr.
Import Zg_infl_c_kit.

Definition PC_LEN_S504 : Z := 0xa2174.
Definition PC_LEN_L1504 : Z := 0xa2218.
Definition PC_LEN_L2504 : Z := 0xa2358.

(* [K504]         11-11: len_E (Z_infl_a_len1A) at the K504 homes: t2 is junk on the chain from LEN_ (CODELENS does
   not reload it), and the decode at PC_LEN_D overwrites it with the mask before any read *)
Definition len_E504 (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  hhomeKJ X r q /\ h26 q = wz (il_NI (ix_L X) + ir_next r) /\ h13 q = wz (il_As (ix_L X) + 7164)
  /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 7164) 3 + SHB).

Section A_LENG504.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma lenG_gate504 : forall X s c r Σ q ms,
  ILOOPk504 RT X (mkW s c r) Σ PC_LEN q ms -> hhomeKJ X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> REGS c r -> PATG X (mkW s c r) -> (ir_have r < 6 \/ ir_left r < 258 \/ 8 <= ir_bits r) ->
  evt asegs (fun ms' => exists q', ILOOPk504 RT X (mkW s c r) Σ PC_LEN_S504 q' ms' /\ hhomeKJ X r q' /\ h26 q' = wz (il_NI (ix_L X) + ir_next r)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HREGS HP HSLOW.
  destruct HL as (m & -> & HMEM & HA). unfold hhomeKJ in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & _).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  assert (HAV : ir_have r < 2^31 /\ ir_left r < 2^31) by (rewrite Pin in Rnh; rewrite Pout in Rpl; lia). clear RH Rin.
  ix_openk XO.
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  zhide. unfold PC_LEN.
  zs. zs. br_cases KG.
  - apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [exact HMEM| exact HA]|]. split; [unfold hhomeKJ; hred; repeat split; reflexivity| hred; reflexivity].
  - zs. zs. br_cases KL.
    + apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [exact HMEM| exact HA]|]. split; [unfold hhomeKJ; hred; repeat split; reflexivity| hred; reflexivity].
    + zs. zs. br_true.
    apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [exact HMEM| exact HA]|]. split; [unfold hhomeKJ; hred; repeat split; reflexivity| hred; reflexivity].
Qed.

Lemma lenG_pre504 : forall X s c r Σ q ms,
  ILOOPk504 RT X (mkW s c r) Σ PC_LEN_S504 q ms -> hhomeKJ X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) ->
  evt asegs (fun ms' => exists q', ILOOPk504 RT X (mkW (iset_back s 0) c r) Σ PC_LEN_D q' ms' /\ len_E504 X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP.
  destruct HL as (m & -> & HMEM & HA). unfold hhomeKJ in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia). clear RH Rin.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_LEN_S504.
  zs. zs. zs. zs. zs. if_true.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold len_E504, hhomeKJ. hred. repeat split; try reflexivity; ireg. }
  unfold iset_back. ired. ma_close_imemk504 RT AF m c.
Qed.

Definition len_L1504 (X : ictx) (s : inflate_state) (r0 r : iregs) (q : iscrh) : Prop :=
  let i := dec_idx1 (is_lenbits s) (ir_hold r) in
  h1 q = wz (il_As (ix_L X) + 8) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 7164) 3 + SHB)
  /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) /\ h28 q = wz (ir_bits r) /\ h7 q = wz (Z.ones (is_lenbits s))
  /\ h29 q = wz (ir_left r0) /\ h19 q = wz (ir_bits r0) /\ h27 q = wz (ir_have r0) /\ h26 q = wz (il_NI (ix_L X) + ir_next r0)
  /\ h6 q = wz (ir_have r) /\ h12 q = wz (il_NI (ix_L X) + ir_next r) /\ h5 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h15 q = wz (ir_bits r) /\ h20 q = wz (ir_hold r) /\ h23 q = wz (il_As (ix_L X) + 116)
  /\ h11 q = wz (cp_addr haII (ix_L X) (is_lencode s) + 4 * i) /\ h17 q = wz (code_bits (code_at s (is_lencode s) i)).

Lemma lenG_loop1504 : forall k X s c r0 r rf Σ q ms,
  ILOOPk504 RT X (mkW s c r) Σ PC_LEN_L1504 q ms -> len_L1504 X s r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_bits r0 -> 0 <= ir_have r0 < 2^31 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r))) ->
  dchk k c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt asegs (DECGk504 RT X Σ s c r0 (DECODE_k k (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits (mkW s c r)) rf
               (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits PC_LEN_J1 (len_Q1 X s r0)) ms.
Proof.
  induction k as [|k IH]; intros X s c r0 r rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL HB0 HH0 Pin Pin1 RN CPO HB HD.
  { exfalso. exact (CK_short0 _ _ _ _ _ _ _ HD HB). }
  destruct HL as (m & -> & HMEM & HA). unfold len_L1504 in HQ. hred_in HQ.
  destruct HQ as (E22 & E16 & E14 & E10 & E30 & E28 & E7 & E29 & E19 & E27 & E26 & E6 & E12 & E5 & E31 & E15 & E20 & E1 & E11 & E17). subst. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL) as (CU1 & CU2 & CU3 & CU4 & CU5).
  destruct (Zg_infl_defs.pulled_eqs r0 r HPL) as (EQ1 & EQ2 & EQ3 & EQ4 & EQ5).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY].
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *.
  pose proof (ones_range15 n RN) as RMK.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0].
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p (dec_idx1 n (ir_hold r)) CPO RI0 ltac:(lia)) as CPR.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_LEN_L1504.
  zs. br_cases K.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (DC_dry k p (dec_idx1 n) code_bits s c r) by lia.
      pose proof (CK_dry _ _ _ _ _ _ _ _ HD HB H0) as ->.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      rewrite (Zg_infl_defs.zx32_small (ir_have r0)) by lia. rewrite Z.shiftl_mul_pow2 by lia.
      apply evt_done. right. exists r. split; [reflexivity|]. split; [exact HPL|].
      eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMK504; [exact HMEM| reflexivity..]| exact HA]. }

  pose proof (CK_pull _ _ _ _ _ _ _ _ HD HB ltac:(lia)) as HD'.
  rewrite (DC_pull k p (dec_idx1 n) code_bits s c r) by lia.
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r0 r HREGS HB0 HPL ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E22' & E2 & E5' & E6' & E3 & E4 & E1' & E8 & E9 & RH1).
  pose proof (hold64_of_pull _ _ RH1 ltac:(lia)) as RH1'.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH1.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y11 y13 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LEN_P1) fc rv mm ro)) end).
  { intros y11 y13. unfold PC_LEN_P1. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    pose proof (dec_idx1_land n (ir_hold (pullr c r)) ltac:(lia) RN) as EI1. pose proof (dec_idx1_range n (ir_hold (pullr c r)) ltac:(lia) RN) as RI1'.
    set (h22 := ir_hold (pullr c r)) in *.
    zs. rewrite EI1. set (i1 := dec_idx1 n h22) in *. set (e1 := code_at s p i1) in *. pose proof (code_bits_range e1) as RB1.
    destruct (CK_range _ _ _ _ _ _ _ _ HD') as [RI1 RN1]. fold h22 i1 e1 in RI1, RN1.
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i1 CPO RI1 ltac:(lia)) as CPR1.
    zs. rewrite (Z.shiftl_mul_pow2 i1 2) by lia. change (2^2) with 4. zs. zs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i1 1 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
      i1 * 4 + 1) HA IN' ltac:(lia) CPO RI1 ltac:(lia) ltac:(lia)) as RD.
    zs. zs. zs. clear RD. zs. if_false.
    zs.
    pose proof (code_rd_bitsA (ALLOC := ALLOC) m (ix_L X) s p i1 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i1 *
      4 + 1)) MI Gc CPO RI1 ltac:(f_equal; lia)) as RD.
    fold e1 in RD. zs. cbv beta. rewrite (bv8_small (code_bits e1)) by lia. clear RD.
    zs. zs. zs. zs. zs. zs.
    zs. br_cases K3.
    *
      assert (K3' : ir_bits (pullr c r) < code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r))))) by (fold h22; fold i1; fold e1; rewrite E6'; lia).
      eapply (IH X s c r0 (pullr c r) rf Σ);
        [ eapply ILOOPk504_intro; try reflexivity; [eapply IMEMK504_regs; [exact HMEM| first [assumption| symmetry; assumption]..]| exact HA]
        | unfold len_L1504; hred; fold p n; fold h22; fold i1; fold e1; rewrite E22', E2, E6'; repeat split; ireg
        | exact XO | exact HS | exact HREGS1 | exact HPL1 | exact HB0 | exact HH0 | exact Pin | exact Pin1 | exact RN | exact CPO | exact K3' | exact HD' ].
    *
      assert (K3' : code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r)))) <= ir_bits (pullr c r)) by (fold h22; fold i1; fold e1; rewrite E6'; lia).
      rewrite (DC_found k p (dec_idx1 n) code_bits s c (pullr c r)) by exact K3'.
      destruct (CK_found _ _ _ _ _ _ _ _ HD' K3') as [_ ->].
      zs. zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split; [reflexivity|]. split; [exact K3'|]. split; [exact RI1|].
      split; [exact HREGS1|]. split; [exact HPL1|]. split.
      -- eapply ILOOPk504_intro; try reflexivity; [eapply IMEMK504_regs; [exact HMEM| first [assumption| symmetry; assumption]..]| exact HA].
      -- unfold len_Q1, len_K. hred. fold p n. fold h22. fold i1. fold e1. rewrite E22', E2, E6'. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma lenG_lvl1504 : forall X s c r rf Σ q ms,
  ILOOPk504 RT X (mkW s c r) Σ PC_LEN_D q ms -> len_E504 X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) ->
  0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  dchk 8 c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt asegs (DECGk504 RT X Σ s c r (DECODE_k 8 (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits (mkW s c r)) rf
               (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits PC_LEN_J1 (len_Q1 X s r)) ms.
Proof.
  intros X s c r rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HE XO HS HREGS HP RN CPO HD.
  destruct HL as (m & -> & HMEM & HA). unfold len_E504, hhomeKJ in HE. hred_in HE.
  destruct HE as ((E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29) & E26 & E13 & E14). subst. hred.
  pose proof HMEM as ((r0 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & _).
  pose proof (Rin (ir_next r)) as RBy.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  apply (id : _ -> hide _) in RH. clear Rin.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *.
  pose proof (dec_idx1_land n (ir_hold r) ltac:(lia) RN) as EI0. pose proof (dec_idx1_range n (ir_hold r) ltac:(lia) RN) as RI0'.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0]. pose proof (ones_range15 n RN) as RMK.
  zhide.
  unfold PC_LEN_D.

  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. rewrite clang_mask32 by lia. zs. rewrite EI0.
  set (i0 := dec_idx1 n (ir_hold r)) in *. set (e0 := code_at s p i0) in *.
  pose proof (code_bits_range e0) as RB0. pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i0 CPO RI0 ltac:(lia)) as
    CPR.
  zs. rewrite (Z.shiftl_mul_pow2 i0 2) by lia. change (2^2) with 4. zs. zs.

  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i0 1 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0
    * 4 + 1) HA IN' ltac:(lia) CPO RI0 ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD. zs. if_true.
  pose proof (code_rd_bitsA (ALLOC := ALLOC) m (ix_L X) s p i0 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0 * 4
    + 1)) MI Gc CPO RI0 ltac:(f_equal; lia)) as RD.
  fold e0 in RD. zs. cbv beta. rewrite (bv8_small (code_bits e0)) by lia. clear RD.
  zs. br_cases K.
  -
    rewrite (DC_found 8 p (dec_idx1 n) code_bits s c r) by (fold i0; fold e0; lia).
    destruct (CK_found _ _ _ _ _ _ _ _ HD ltac:(fold i0; fold e0; lia)) as [_ ->].
    zs. zs. zs. zs.
    apply evt_done. left. eexists r, _. split; [reflexivity|]. split; [reflexivity|]. split; [fold i0; fold e0; lia|]. split; [exact RI0|].
    split; [exact HREGS|]. split; [unfold hide in RH; exact (pulled_refl r Rh (conj RB RH))|].
    split; [eapply ILOOPk504_intro; try reflexivity; [exact HMEM| exact HA]|].
    unfold len_Q1, len_K. hred. fold p. fold n. fold i0. fold e0. repeat split; try reflexivity; ireg.
  - assert (K' : ir_bits r < code_bits (code_at s p (dec_idx1 n (ir_hold r)))) by (fold i0; fold e0; exact K).
    zs. zs. zs. zs. zs. unfold hide in RH.
    eapply (lenG_loop1504 8%nat X s c r r rf Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk504_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold len_L1504; hred; fold p n; fold i0; fold e0; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact HREGS | apply pulled_refl; [exact Rh| exact (conj RB RH)] | lia | lia | exact Pin | exact Pin1 | exact RN | exact CPO
      | exact K' | exact HD ].
Qed.

Definition len_L2504 (X : ictx) (s : inflate_state) (last : Z) (r0 r1 r : iregs) (q : iscrh) : Prop :=
  let i := dec_idx2 last (ir_hold r) in
  h1 q = wz (il_As (ix_L X) + 8) /\ h16 q = wz (cp_addr haII (ix_L X) (is_lencode s)) /\ h14 q = wz (Z.shiftr (il_As (ix_L X) + 7164) 3 + SHB)
  /\ h10 q = wz (ix_Fr X) /\ h23 q = wz (il_As (ix_L X) + 116)
  /\ h22 q = wz (ir_left r0) /\ h17 q = wz (code_bits last) /\ h7 q = wz (code_val last) /\ h29 q = wz (Z.ones (code_bits last + code_op last))
  /\ h5 q = wz (il_NI (ix_L X) + ir_next r1) /\ h6 q = wz (ir_have r1) /\ h15 q = wz (ir_bits r1)
  /\ h27 q = wz (ir_have r) /\ h12 q = wz (il_NI (ix_L X) + ir_next r) /\ h26 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h28 q = wz (ir_bits r) /\ h30 q = wz (ir_bits r) /\ h20 q = wz (ir_hold r)
  /\ h11 q = wz (cp_addr haII (ix_L X) (is_lencode s) + 4 * i) /\ h13 q = wz (code_bits (code_at s (is_lencode s) i)).

Lemma lenG_loop2504 : forall k X s c r0 r1 r rf last Σ q ms,
  ILOOPk504 RT X (mkW s c r) Σ PC_LEN_L2504 q ms -> len_L2504 X s last r0 r1 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r1 r -> 0 <= ir_bits r1 -> 0 <= ir_have r1 < 2^31 ->
  ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_put r = ir_put r0 -> ir_left r = ir_left r0 -> ir_ret r = ir_ret r0 ->
  ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 -> cp_ofs_ok (is_lencode s) ->
  0 <= code_bits last -> 0 <= code_op last -> code_bits last + code_op last <= 31 -> 0 <= code_val last < 2^16 ->
  ir_bits r < dec_need2 last (code_at s (is_lencode s) (dec_idx2 last (ir_hold r))) ->
  dchk k c (dec_idx2 last) (dec_need2 last) (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt asegs (DECGk504 RT X Σ s c r1 (DECODE_k k (is_lencode s) (dec_idx2 last) (dec_need2 last) (mkW s c r)) rf
               (is_lencode s) (dec_idx2 last) (dec_need2 last) PC_LEN_J2 (len_Q2 X s last r0 r1)) ms.
Proof.
  induction k as [|k IH]; intros X s c r0 r1 r rf last Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL HB0 HH0 EI EO EP EL ER Pin Pin1 CPO RLB ROP K31 RVAL HB HD.
  { exfalso. exact (CK_short0 _ _ _ _ _ _ _ HD HB). }
  destruct HL as (m & -> & HMEM & HA). unfold len_L2504 in HQ. hred_in HQ.
  destruct HQ as (E22 & E16 & E14 & E10 & E30 & E26 & E17 & E1 & E28 & E5 & E6 & E15 & E27 & E12 & E19 & E29 & E31 & E20 & E11 & E13). subst. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r1 r HPL) as (CU1 & CU2 & CU3 & CU4 & CU5).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY].
  set (p := is_lencode s) in *.
  pose proof (ones_range31 (code_bits last + code_op last) ltac:(lia)) as RMK2. set (mk2 := Z.ones (code_bits last + code_op last)) in *.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0].
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p (dec_idx2 last (ir_hold r)) CPO RI0 ltac:(lia)) as CPR.
  pose proof (code_bits_range (code_at s p (dec_idx2 last (ir_hold r)))) as RB0'.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_LEN_L2504.
  zs. br_cases K.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (DC_dry k p (dec_idx2 last) (dec_need2 last) s c r) by lia.
      pose proof (CK_dry _ _ _ _ _ _ _ _ HD HB H0) as ->.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      rewrite (Zg_infl_defs.zx32_small (ir_have r1)) by lia. rewrite Z.shiftl_mul_pow2 by lia.
      apply evt_done. right. exists r. split; [reflexivity|]. split; [exact HPL|].
      eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMK504; [exact HMEM| reflexivity..]| exact HA]. }

  pose proof (CK_pull _ _ _ _ _ _ _ _ HD HB ltac:(lia)) as HD'.
  rewrite (DC_pull k p (dec_idx2 last) (dec_need2 last) s c r) by lia.
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r1 r HREGS HB0 HPL ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E22' & E2 & E5' & E6' & E3 & E4 & E1' & E8 & E9 & RH1).
  pose proof (hold64_of_pull _ _ RH1 ltac:(lia)) as RH1'.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH1.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y11 y13 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 y11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LEN_P2) fc rv mm ro)) end).
  { intros y11 y13. unfold PC_LEN_P2. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    set (h2 := ir_hold (pullr c r)) in *.
    pose proof (land_ones_le h2 (code_bits last + code_op last) ltac:(lia)) as RHM2. fold mk2 in RHM2.
    zs. set (hm2 := Z.land h2 mk2) in *.
    pose proof (shiftr_le hm2 (code_bits last) ltac:(lia) ltac:(lia)) as RSH2.
    zs. rewrite (srlw_small hm2 (code_bits last)) by lia. set (sh2 := hm2 ≫ code_bits last) in *.
    zs.
    assert (EI3 : sh2 + code_val last = dec_idx2 last h2) by (unfold sh2, hm2, mk2; rewrite dec_idx2_clang by lia; reflexivity).
    zs. zs. rewrite (zext32_x4 (sh2 + code_val last)) by lia. rewrite EI3.
    set (i3 := dec_idx2 last h2) in *. set (e3 := code_at s p i3) in *. pose proof (code_bits_range e3) as RB3.
    assert (EN3 : dec_need2 last e3 = code_bits last + code_bits e3) by (unfold dec_need2; rewrite wrap32_id by lia; reflexivity).
    destruct (CK_range _ _ _ _ _ _ _ _ HD') as [RI3 RN3]. fold h2 i3 e3 in RI3, RN3.
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i3 CPO RI3 ltac:(lia)) as CPR3.
    zs. zs.
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i3 1 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4
      * i3 + 1) HA IN' ltac:(lia) CPO RI3 ltac:(lia) ltac:(lia)) as RD.
    zs. zs. zs. clear RD. zs. if_false.
    pose proof (code_rd_bitsA (ALLOC := ALLOC) m (ix_L X) s p i3 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 *
      i3 + 1)) MI Gc CPO RI3 ltac:(f_equal; lia)) as RD.
    fold e3 in RD. zs. cbv beta. rewrite (bv8_small (code_bits e3)) by lia. clear RD.
    zs. zs. zs. zs. zs. zs. 
    zs. br_cases K3.
    *
      assert (K3' : ir_bits (pullr c r) < dec_need2 last (code_at s p (dec_idx2 last (ir_hold (pullr c r))))) by (fold h2; fold i3; fold e3; rewrite EN3, E6'; lia).
      eapply (IH X s c r0 r1 (pullr c r) rf last Σ);
        [ eapply ILOOPk504_intro; try reflexivity; [eapply IMEMK504_regs; [exact HMEM| first [assumption| symmetry; assumption]..]| exact HA]
        | unfold len_L2504; hred; fold p; fold mk2; fold h2; fold i3; fold e3; rewrite E22', E2, E6'; repeat split; ireg
        | exact XO | exact HS | exact HREGS1 | exact HPL1 | exact HB0 | exact HH0
        | rewrite E1'; exact EI | rewrite E8; exact EO | rewrite E3; exact EP | rewrite E4; exact EL | rewrite E9; exact ER
        | exact Pin | exact Pin1 | exact CPO | exact RLB | exact ROP | exact K31 | exact RVAL | exact K3' | exact HD' ].
    *
      assert (K3' : dec_need2 last (code_at s p (dec_idx2 last (ir_hold (pullr c r)))) <= ir_bits (pullr c r)) by (fold h2; fold i3; fold e3; rewrite EN3, E6'; lia).
      rewrite (DC_found k p (dec_idx2 last) (dec_need2 last) s c (pullr c r)) by exact K3'.
      destruct (CK_found _ _ _ _ _ _ _ _ HD' K3') as [_ ->].
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split; [reflexivity|]. split; [exact K3'|]. split; [exact RI3|].
      split; [exact HREGS1|]. split; [exact HPL1|]. split.
      -- eapply ILOOPk504_intro; try reflexivity; [eapply IMEMK504_regs; [exact HMEM| first [assumption| symmetry; assumption]..]| exact HA].
      -- unfold len_Q2. hred. fold p. fold h2. fold i3. fold e3. rewrite E22', E2, E6'. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma lenG_lvl2504 : forall X s c r0 r1 rf Σ q ms,
  ILOOPk504 RT X (mkW s c r1) Σ PC_LEN_J1 q ms -> len_Q1 X s r0 r1 q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r0) ->
  REGS c r1 -> ir_in r1 = ir_in r0 -> ir_out r1 = ir_out r0 -> ir_put r1 = ir_put r0 -> ir_left r1 = ir_left r0 -> ir_ret r1 = ir_ret r0 ->
  0 <= dec_idx1 (is_lenbits s) (ir_hold r1) < ctab_size (is_lencode s) -> cp_ofs_ok (is_lencode s) ->
  forall last, last = code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) ->
  len_two (code_op last) = true -> code_bits last <= ir_bits r1 -> code_bits last + code_op last <= 31 ->
  dchk 8 c (dec_idx2 last) (dec_need2 last) (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r1 = Some rf ->
  evt asegs (DECGk504 RT X Σ s c r1 (DECODE_k 8 (is_lencode s) (dec_idx2 last) (dec_need2 last) (mkW s c r1)) rf
               (is_lencode s) (dec_idx2 last) (dec_need2 last) PC_LEN_J2 (len_Q2 X s last r0 r1)) ms.
Proof.
  intros X s c r0 r1 rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP
         HREGS EI EO EP EL ER RI CPO last ELAST TWO KB K31 HD.
  destruct HL as (m & -> & HMEM & HA).
  unfold len_Q1, len_K in HQ. hred_in HQ. destruct HQ as (E11 & E17 & E5 & E6 & E15 & E20 & E22 & E16 & E14 & E10 & E30 & E31 & E28 & E7 & E29).
  subst x11 x17 x5 x6 x15 x20 x1 x16 x14 x10 x30 x31 x28 x23 x29. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  destruct (PATG_bufsA X s c r0 HP) as (Pin & Pin1 & _).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r1 < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY].
  set (p := is_lencode s) in *. set (i := dec_idx1 (is_lenbits s) (ir_hold r1)) in *. rewrite <- ELAST in *.
  pose proof (code_op_range last) as ROP. pose proof (code_val_range last) as RVAL. pose proof (code_bits_range last) as RBITS.
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i CPO RI ltac:(lia)) as CPR.
  pose proof (len_two_true _ ROP TWO) as K15.
  assert (RH64 : 0 <= ir_hold r1 < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  pose proof (Rin (ir_next r1)) as RBy. apply (id : _ -> hide _) in RH.
  zhide. unfold PC_LEN_J1.

  zs. pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i 2 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
    4 * i + 2) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD. zs. if_true.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i 0 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 *
    i) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD.
  pose proof (code_rd_valA (ALLOC := ALLOC) m (ix_L X) s p i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 * i +
    2)) MI Gc CPO RI ltac:(f_equal; lia)) as RD.
  rewrite <- ELAST in RD. zs. rewrite zx16_small by lia. clear RD. zs. if_true.
  pose proof (code_rd_opA (ALLOC := ALLOC) m (ix_L X) s p i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 * i)) MI
    Gc CPO RI ltac:(f_equal; lia)) as RD.
  rewrite <- ELAST in RD. zs. cbv beta. rewrite (bv8_small (code_op last)) by lia. clear RD.
  zs. zs. zs. br_cases K0.
  { exfalso. clear - K15 K0. lia. }

  pose proof (ones_range31 (code_bits last + code_op last) ltac:(lia)) as RMK2.
  pose proof (land_ones_le (ir_hold r1) (code_bits last + code_op last) ltac:(lia)) as RHM.
  zs. zs. zs. zs. zs. rewrite clang_mask32 by lia. set (mk2 := Z.ones (code_bits last + code_op last)) in *.
  zs. set (hm := Z.land (ir_hold r1) mk2) in *.
  pose proof (shiftr_le hm (code_bits last) ltac:(lia) ltac:(lia)) as RSH.
  zs. rewrite (srlw_small hm (code_bits last)) by lia. set (sh := hm ≫ code_bits last) in *.
  zs.
  assert (EI2 : sh + code_val last = dec_idx2 last (ir_hold r1)) by (rewrite dec_idx2_clang by lia; reflexivity).
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI2 RN2].
  zs. zs. rewrite (zext32_x4 (sh + code_val last)) by lia. rewrite EI2.
  set (i2 := dec_idx2 last (ir_hold r1)) in *. set (e2 := code_at s p i2) in *. pose proof (code_bits_range e2) as RB2.
  assert (EN2 : dec_need2 last e2 = code_bits last + code_bits e2) by (unfold dec_need2; rewrite wrap32_id by lia; reflexivity).
  rewrite EN2 in *.
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i2 CPO RI2 ltac:(lia)) as CPR2.
  zs. zs.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i2 1 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 *
    i2 + 1) HA IN' ltac:(lia) CPO RI2 ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD. zs. if_true.
  
  pose proof (code_rd_bitsA (ALLOC := ALLOC) m (ix_L X) s p i2 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 * i2
    + 1)) MI Gc CPO RI2 ltac:(f_equal; lia)) as RD.
  fold e2 in RD. zs. cbv beta. rewrite (bv8_small (code_bits e2)) by lia. clear RD.
  zs.
  zs. br_cases K.
  -
    rewrite (DC_found 8 p (dec_idx2 last) (dec_need2 last) s c r1) by (fold i2; fold e2; rewrite EN2; lia).
    destruct (CK_found _ _ _ _ _ _ _ _ HD ltac:(fold i2; fold e2; rewrite EN2; lia)) as [_ ->].
    zs. zs. zs.
    apply evt_done. left. eexists r1, _. split; [reflexivity|]. split; [reflexivity|]. split; [fold i2; fold e2; rewrite EN2; lia|]. split; [exact RI2|].
    split; [exact HREGS|]. split; [unfold hide in RH; exact (pulled_refl r1 Rh (conj RB RH))|].
    split; [eapply ILOOPk504_intro; try reflexivity; [exact HMEM| exact HA]|].
    unfold len_Q2. hred. fold p. fold i2. fold e2. repeat split; try reflexivity; ireg.
  - assert (K' : ir_bits r1 < dec_need2 last (code_at s p (dec_idx2 last (ir_hold r1)))) by (fold i2; fold e2; rewrite EN2; lia).
    zs. zs. zs. zs. zs. unfold hide in RH.
    eapply (lenG_loop2504 8%nat X s c r0 r1 r1 rf last Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk504_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold len_L2504; hred; fold p; fold mk2; fold i2; fold e2; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact HREGS | apply pulled_refl; [exact Rh| exact (conj RB RH)] | lia | lia
      | exact EI | exact EO | exact EP | exact EL | exact ER | exact Pin | exact Pin1 | exact CPO | lia | lia | exact K31 | lia | exact K' | exact HD ].
Qed.

Lemma lenG_j2504 : forall X s c r0 r1 r2 last Σ q ms,
  ILOOPk504 RT X (mkW s c r0) Σ PC_LEN_J2 q ms -> len_Q2 X s last r0 r1 r2 q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r0) ->
  0 <= dec_idx2 last (ir_hold r2) < ctab_size (is_lencode s) -> cp_ofs_ok (is_lencode s) ->
  0 <= code_bits last -> code_bits last <= ir_bits r2 <= 63 -> 0 <= ir_hold r2 < 2^64 -> 0 <= ir_put r0 <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q', ILOOPk504 RT X (mkW (iset_back s (code_bits last)) c r0) Σ PC_LEN_T q' ms'
                        /\ len_QT X (code_at s (is_lencode s) (dec_idx2 last (ir_hold r2))) (ddrop r2 (code_bits last)) r0 q') ms.
Proof.
  intros X s c r0 r1 r2 last Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RI CPO RLB RB RH RPUT.
  destruct HL as (m & -> & HMEM & HA).
  unfold len_Q2 in HQ. hred_in HQ. destruct HQ as (E11 & E13 & E19 & E27 & E31 & E20 & E17 & E1 & E26 & E22 & E16 & E14 & E10 & E30).
  subst x11 x13 x26 x27 x28 x20 x17 x7 x22 x1 x16 x14 x10 x23. hred.
  pose proof HMEM as ((r9 & v504 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_WfT X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_WfT X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfT X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfT RT X Σ XO HS)]. }
  unfold ix_WfT, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold isT in GT. destruct GT as (padT & GT). unfold isT_cells in GT.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (i := dec_idx2 last (ir_hold r2)) in *. set (e := code_at s p i) in *.
  pose proof (code_op_range e) as ROP. pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI.
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i CPO RI ltac:(lia)) as CPR.
  zhide. unfold PC_LEN_J2.
  zs. pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i 2 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
    4 * i + 2) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD. zs. if_true.
  pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m (ix_L X) p i 0 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 *
    i) HA IN' ltac:(lia) CPO RI ltac:(lia) ltac:(lia)) as RD.
  zs. zs. zs. clear RD.
  pose proof (code_rd_valA (ALLOC := ALLOC) m (ix_L X) s p i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 * i +
    2)) MI Gc CPO RI ltac:(f_equal; lia)) as RD.
  fold e in RD. zs. rewrite zx16_small by lia. clear RD.
  zs. zs. zs. zs. if_true.
  zs.
  pose proof (code_rd_opA (ALLOC := ALLOC) m (ix_L X) s p i (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + 4 * i)) MI
    Gc CPO RI ltac:(f_equal; lia)) as RD.
  fold e in RD. zs. cbv beta. rewrite (bv8_small (code_op e)) by lia. clear RD.
  zs. if_true.
  zs. rewrite (land63_small (code_bits last)) by lia. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs.
  apply evt_done. eexists. split; [eapply ILOOPk504_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold len_QT, ddrop. hred. ired. fold p. fold i. fold e. repeat split; try reflexivity; ireg. }
  unfold iset_back. ired. ma_close_imemk504 RT AF m c.
Qed.
End A_LENG504.
