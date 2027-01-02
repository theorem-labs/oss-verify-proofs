(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                                md5                                  *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_a_codelens1A.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_a_codelens1A.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Zg_infl_a_codelens1A.v, source md5
  , moved md5                                  *)
(* reloc-p4cfb dea7185dfed3c88e0142d9044e497316 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.AsanAcct.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.NodesA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.SysStep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.StoreFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Str_tac.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Startup_glue.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.P.Z_infl_a_lenlens1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_c_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ItableModel.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_TABLE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENLENS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_CODELENS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_CODELENS11.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeA5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_cache_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.R_isPoisoned.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_vmgrow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_ifaceVI.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.D_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lift.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.I_lkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.X_atexit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_ienv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_tableA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_lenlens1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_lenlensA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_a_codelens1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.B.R_cache_defs_x.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation bsegs := RtImageB.rtb_psegs.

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

Definition PC_CL_L1g : Z := 0xa2614.
(* [B14 build b5zr14] g-residue             the repeat loops' ASan slow checks (        /         /                      )
   clobber s9 and t3 at 1.4 B (1.3.1: s10 and t3), so their REST states free positions 25 and 28. *)
Definition PC_CL_H16 : Z := 0xa27f0.
Definition PC_CL_H17 : Z := 0xa2774.
Definition PC_CL_H18 : Z := 0xa286c.
Definition cl_pch (val : Z) : Z := if val =? 16 then PC_CL_H16 else if val =? 17 then PC_CL_H17 else PC_CL_H18.

Section A_CL1G.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition DECGcq (nl : Z) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (rb : iregs) (RES : ares Z) (rf : iregs) (p : codeptr) (index need : Z -> Z)
    (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, RES = ARun (code_at s p (index (ir_hold r1))) (mkW s c r1)
                  /\ rf = r1
                  /\ need (code_at s p (index (ir_hold r1))) <= ir_bits r1
                  /\ 0 <= index (ir_hold r1) < ctab_size p
                  /\ REGS c r1 /\ pulled rb r1
                  /\ ILOOPc RT nl (ir_bits rb) (ir_next r1) X (mkW s c rb) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, RES = ALeave (mkW s c r1) /\ pulled rb r1 /\ ILEAVE RT X (mkW s c r1) Σ ms').

Definition NBGcq (nl b nx : Z) (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (rb : iregs) (RES : ares unit) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r2 q, RES = ARun tt (mkW s c r2) /\ ILOOPc RT nl b nx X (mkW s c rb) Σ pcj q ms' /\ Q r2 q)
    \/ (exists r2, RES = ALeave (mkW s c r2) /\ ILEAVE RT X (mkW s c r2) Σ ms').

Lemma clG_entry : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_CODELENS q ms -> CLE X r q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  0 <= is_have s <= 320 -> 257 <= is_nlen s <= 286 -> 1 <= is_ndist s <= 30 -> 0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt bsegs (fun ms' => exists q',
     if is_have s <? is_nlen s + is_ndist s
     then ILOOPc RT (is_nlen s) (ir_bits r) (ir_next r) X (mkW s c r) Σ PC_CL_B q' ms' /\ CLB X s r (is_have s) q'
     else ILOOPc RT (is_nlen s) (ir_bits r) (ir_next r) X (mkW s c r) Σ PC_CL_X q' ms' /\ CLX X r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP RH RNL RND RN CPO RPUT.
  unfold CLE in HQ. hred_in HQ. destruct HQ as (E1 & E5 & E17 & E23).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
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
  pose proof (ones_range15 (is_lenbits s) RN) as RMK.
  assert (RHV' : - 2^31 <= is_have s < 2^31) by lia. assert (RNL' : - 2^31 <= is_nlen s < 2^31) by lia. assert (RND' : - 2^31 <= is_ndist s < 2^31) by lia.
  zhide. unfold PC_CODELENS.

  zs. zs. zs. zs. zs. if_true.

  zs. zs. zs. zs. zs. zs. if_true.

  zs. zs. zs. zs. zs. zs. zs. if_true.

  zs. zs. zs. zs. zs. zs.
  zs. br_cases K.
  -
    replace (is_have s <? is_nlen s + is_ndist s) with false by (symmetry; apply Z.ltb_ge; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLX. hred. repeat split; try reflexivity; ireg. }
    ma_close_imemc RT AF m c.
  - replace (is_have s <? is_nlen s + is_ndist s) with true by (symmetry; apply Z.ltb_lt; lia).

    (* [B14 build b5zr13] g-residue: 1.4 loads &lenbits (slot 192) after the lencode shadow test (       ); 1.3.1 before *)
    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs. rewrite clang_mask32 by lia. zs. zs.
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLB, CLK. hred. repeat split; try reflexivity; ireg. }
    ma_close_imemc RT AF m c.
Qed.

Definition cl_L1 (X : ictx) (s : inflate_state) (r0 r : iregs) (q : iscrh) : Prop :=
  h31 q = wz (ir_bits r) /\ h29 q = wz (ir_bits r) /\ h25 q = wz (- ir_bits r) /\ h23 q = wz (ir_hold r)
  /\ h30 q = wz (ir_have r) /\ h26 q = wz (ir_have r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h28 q = wz (il_NI (ix_L X) + ir_next r0) /\ h19 q = wz (ir_have r0) /\ h6 q = wz (Z.shiftl (ir_have r0) 32)
  /\ h16 q = wz (is_have s) /\ h22 q = wz 1 /\ CLK X s q.

Lemma clG_loop1 : forall k X s c r0 r rf Σ q ms,
  ILOOPc RT (is_nlen s) (ir_bits r0) (ir_next r) X (mkW s c r0) Σ PC_CL_L1g q ms -> cl_L1 X s r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 -> PATG X (mkW s c r) ->
  0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r))) ->
  dchk k c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt bsegs (DECGcq (is_nlen s) X Σ s c r0 (DECODE_k k (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits (mkW s c r)) rf
               (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits PC_CL_J (cl_QJ X s)) ms.
Proof.
  induction k as [|k IH]; intros X s c r0 r rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL0 HAV0 HB0 HP RN CPO HB HD.
  { exfalso. exact (CK_short0 _ _ _ _ _ _ _ HD HB). }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  apply (id : _ -> hide _) in Pwin.
  unfold cl_L1, CLK in HQ. hred_in HQ.
  destruct HQ as (E31 & E29 & E25 & E23 & E30 & E20 & E11 & E28 & E26 & E6 & E16 & E22 & (E5 & E7 & E12 & E15 & E17 & E1)). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. clear Fin Fout Fput Fret Fleft r9. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *.
  pose proof (ones_range15 n RN) as RMK.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0].
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p 0 CPO ltac:(lia) ltac:(lia)) as CPR0.
  zhide. unfold PC_CL_L1g.
  zstep. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (DC_dry k p (dec_idx1 n) code_bits s c r) by lia.
      pose proof (CK_dry _ _ _ _ _ _ _ _ HD HB H0) as ->.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs.
      zs. zs. zs. if_true.
      rewrite ?(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_c_tabA.shl32_shr32
        (ir_have r0)) in FRM by lia. rewrite
        ?(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_c_tabA.shl32_shr32 (ir_have
        r0)) by lia.
      rewrite ?(R_cache_defs_x.shl32_shr32 (ir_have r0)) in FRM by lia. rewrite ?(R_cache_defs_x.shl32_shr32 (ir_have r0)) by lia.
      rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_zx32 (ir_have r0)) by lia.
      rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|]. split; [exact HPL0|].
      rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
      replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh CPO RN p n H0 PC1 PC2 PC3 PC4 PC5 HAV0 HB0; ma_close_imeml_C RT AF m c).
      all: ireg. }

  pose proof (CK_pull _ _ _ _ _ _ _ _ HD HB ltac:(lia)) as HD'.
  rewrite (DC_pull k p (dec_idx1 n) code_bits s c r) by lia.
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r0 r HREGS HB0 HPL0 ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5' & E6' & E3 & E4 & E7' & E8 & E9 & RH1).
  pose proof (hold64_of_pull _ _ RH1 ltac:(lia)) as RH1'.
  pose proof (PATG_pulledA X s c r (pullr c r) HP (proj1 (proj2 (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia))))) as HP1.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH1.
  zs. zs. zs. br_true. zs. zs. br_true.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y10 y13 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 y10 x11 x12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_CL_P1) fc rv mm ro)) end).
  { intros y10 y13. unfold PC_CL_P1. unfold iin in IN.

    zs.
    pose proof (u8ro_read bsegs _ _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    unfold hide in RH1.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    pose proof (dec_idx1_land n (ir_hold (pullr c r)) ltac:(lia) RN) as EI1. pose proof (dec_idx1_range n (ir_hold (pullr c r)) ltac:(lia) RN) as RI1'.
    set (h1 := ir_hold (pullr c r)) in *.
    zs. rewrite EI1. destruct (CK_range _ _ _ _ _ _ _ _ HD') as [RI1 RN1]. fold h1 in RI1, RN1.
    set (i1 := dec_idx1 n h1) in *. set (e1 := code_at s p i1) in *. pose proof (code_bits_range e1) as RB1. pose proof (code_w_range e1) as RW1.
    pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p i1 CPO RI1 ltac:(lia)) as CPR1.

    zs. rewrite (Z.shiftl_mul_pow2 i1 2) by lia. change (2^2) with 4. zs. zs. br_true.
    zs. zs. zs.
    zs. zs. zs. zs. zs. rewrite xor_guard1 by lia. zs. rewrite ?swrap32_small by lia. zs. zs.
    zstep. first [br_true | if_true].

    zs. rewrite (Z.shiftl_mul_pow2 i1 2) by lia. change (2^2) with 4. zs. zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m1 (ix_L X) p i1 0 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p
        + i1 * 4) (AM m1 MU WM) IN' ltac:(lia) CPO RI1 ltac:(lia) ltac:(lia)) as RD end.
    zs. clear RD. zs. if_false.
    zs. zs. zs.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m1 (ix_L X) p i1 3 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p
        + i1 * 4 + 3) (AM m1 MU WM) IN' ltac:(lia) CPO RI1 ltac:(lia) ltac:(lia)) as RD end.
    zs. clear RD. zs. if_false.
    lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
      pose proof (xo_os _ XO) as XOS; unfold apart in XOS; pose proof (icodes_munch bsegs m m1 (ix_L X) s _ Gc MU ltac:(cbn [disjoint_from]; clear - XOS XSt XAs XNo XLay; lia)) as Gc1; clear XOS;
      lazymatch goal with MI1 : mem_inv bsegs m1 |- _ =>
      pose proof (code_rd_valA (ALLOC := ALLOC) m1 (ix_L X) s p i1 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i1
        * 4 + 2)) MI1 Gc1 CPO RI1 ltac:(f_equal; lia)) as RD end end.
    fold e1 in RD. zs. rewrite zx16_small by (pose proof (code_val_range e1); lia). clear RD.
    lazymatch goal with Gc1 : icodes bsegs ?m1 _ _ |- _ =>
      lazymatch goal with MI1 : mem_inv bsegs m1 |- _ =>
      pose proof (code_rd_loA (ALLOC := ALLOC) m1 (ix_L X) s p i1 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i1 *
        4)) MI1 Gc1 CPO RI1 ltac:(f_equal; lia)) as RD end end.
    fold e1 in RD. zs. rewrite zx16_small by (pose proof (code_lo_range e1); lia). clear RD. clear Gc1.
    zs. zs. rewrite code_w_or_step. zs. zs. rewrite code_w_bits.
    zstep. br_cases K3.
    *
      assert (K3' : code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r)))) <= ir_bits (pullr c r)) by (fold h1; fold i1; fold e1; rewrite E6'; lia).
      rewrite (DC_found k p (dec_idx1 n) code_bits s c (pullr c r)) by exact K3'.
      destruct (CK_found _ _ _ _ _ _ _ _ HD' K3') as [_ ->].
      unfold hide in Pwin. unfold hide in RH1.
      apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split; [reflexivity|]. split; [exact K3'|]. split; [subst i1 h1; exact RI1|].
      split; [exact HREGS1|]. split; [exact HPL1|]. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold cl_QJ, CLK. hred. subst e1 i1 h1. fold p. fold n. repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia | pullr_rw c r; ireg ]. }
      subst e1 i1 h1. pullr_rw c r.
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh CPO RN p n NXT RI1 RN1 Qp Ql Qi Qo Qr; ma_close_imemc RT AF m c).
      all: try (pullr_rw c r; ireg).
    *
      assert (K3' : ir_bits (pullr c r) < code_bits (code_at s p (dec_idx1 n (ir_hold (pullr c r))))) by (fold h1; fold i1; fold e1; rewrite E6'; lia).
      unfold hide in Pwin. unfold hide in RH1.
      eapply (IH X s c r0 (pullr c r) rf Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]
        | unfold cl_L1, CLK; hred; subst e1 i1 h1; fold p; fold n; repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia | pullr_rw c r; ireg ]
        | exact XO | exact HS | exact HREGS1 | exact HPL1 | exact HAV0 | exact HB0 | exact HP1 | exact RN | exact CPO | exact K3' | exact HD' ].
      subst e1 i1 h1. pullr_rw c r.
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh CPO RN p n NXT RI1 RN1 Qp Ql Qi Qo Qr; ma_close_imemc RT AF m c).
      all: try (pullr_rw c r; ireg). }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma clG_dec : forall X s c r rf Σ q ms,
  ILOOPc RT (is_nlen s) (ir_bits r) (ir_next r) X (mkW s c r) Σ PC_CL_B q ms -> CLB X s r (is_have s) q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) ->
  0 <= is_lenbits s <= 15 -> cp_ofs_ok (is_lencode s) ->
  dchk 8 c (dec_idx1 (is_lenbits s)) code_bits (ctab_size (is_lencode s)) (code_at s (is_lencode s)) r = Some rf ->
  evt bsegs (DECGcq (is_nlen s) X Σ s c r (DECODE_k 8 (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits (mkW s c r)) rf
               (is_lencode s) (dec_idx1 (is_lenbits s)) code_bits PC_CL_J (cl_QJ X s)) ms.
Proof.
  intros X s c r rf Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP RN CPO HD.
  unfold CLB, CLK in HQ. hred_in HQ.
  destruct HQ as ((E5 & E7 & E12 & E15 & E17 & E1) & E16 & E26 & E23 & E28). subst.
  iarm_openc HL. hred.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))) by (rewrite <- Pout; lia).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *.
  pose proof (dec_idx1_land n (ir_hold r) ltac:(lia) RN) as EI0. pose proof (dec_idx1_range n (ir_hold r) ltac:(lia) RN) as RI0'.
  destruct (CK_range _ _ _ _ _ _ _ _ HD) as [RI0 RN0]. pose proof (ones_range15 n RN) as RMK.
  pose proof (cp_addr_bnd (ALLOC := ALLOC) (ix_L X) p 0 CPO ltac:(lia) ltac:(lia)) as CPR0.
  zhide.
  unfold PC_CL_B.

  zs. zs. br_true.
  zs. rewrite EI0.
  set (i0 := dec_idx1 n (ir_hold r)) in *. set (e0 := code_at s p i0) in *.
  pose proof (code_bits_range e0) as RB0. pose proof (code_w_range e0) as RW0. pose proof (cp_addr_bnd (ALLOC := ALLOC)
    (ix_L X) p i0 CPO RI0 ltac:(lia)) as CPR.

  zs. rewrite (Z.shiftl_mul_pow2 i0 2) by lia. change (2^2) with 4. zs. zs. br_true.
  zs. zs. zs. rewrite xor_guard by lia.
  replace (0 <? cp_addr haII (ix_L X) p) with true by (symmetry; apply Z.ltb_lt; lia). cbn [Z.b2z].
  zs. first [br_true | if_true].

  zs. zs. zs. zs. zs. zs. rewrite ?land_u32_small by lia.
  zs. zs. zs.

  zs. rewrite (Z.shiftl_mul_pow2 i0 2) by lia. change (2^2) with 4. zs. zs. zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m1 (ix_L X) p i0 0 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
      i0 * 4) (AM m1 MU WM) IN' ltac:(lia) CPO RI0 ltac:(lia) ltac:(lia)) as RD end.
  zs. clear RD. zs. if_false.
  zs. zs. zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    pose proof (code_granule0 (ALLOC := ALLOC) RT AF Σ m1 (ix_L X) p i0 3 (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p +
      i0 * 4 + 3) (AM m1 MU WM) IN' ltac:(lia) CPO RI0 ltac:(lia) ltac:(lia)) as RD end.
  zs. clear RD. zs. if_false.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    pose proof (xo_os _ XO) as XOS; unfold apart in XOS; pose proof (icodes_munch bsegs m m1 (ix_L X) s _ Gc MU ltac:(cbn [disjoint_from]; clear - XOS XSt XAs XNo XLay; lia)) as Gc1; clear XOS;
    lazymatch goal with MI1 : mem_inv bsegs m1 |- _ =>
    pose proof (code_rd_valA (ALLOC := ALLOC) m1 (ix_L X) s p i0 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0 *
      4 + 2)) MI1 Gc1 CPO RI0 ltac:(f_equal; lia)) as RD end end.
  fold e0 in RD. zs. rewrite zx16_small by (pose proof (code_val_range e0); lia). clear RD.
  lazymatch goal with Gc1 : icodes bsegs ?m1 _ _ |- _ =>
    lazymatch goal with MI1 : mem_inv bsegs m1 |- _ =>
    pose proof (code_rd_loA (ALLOC := ALLOC) m1 (ix_L X) s p i0 (wa (cp_addr (haII (ALLOC := ALLOC)) (ix_L X) p + i0 *
      4)) MI1 Gc1 CPO RI0 ltac:(f_equal; lia)) as RD end end.
  fold e0 in RD. zs. rewrite zx16_small by (pose proof (code_lo_range e0); lia). clear RD. clear Gc1.
  zs. zs. rewrite code_w_or_step. zs. zs. rewrite code_w_bits.
  zstep. br_cases K.
  -
    rewrite (DC_found 8 p (dec_idx1 n) code_bits s c r) by (fold i0; fold e0; lia).
    destruct (CK_found _ _ _ _ _ _ _ _ HD ltac:(fold i0; fold e0; lia)) as [_ ->].
    apply evt_done. left. eexists r, _. split; [reflexivity|]. split; [reflexivity|]. split; [fold i0; fold e0; lia|]. split; [exact RI0|].
    split; [exact HREGS|]. split; [unfold hide in RH; exact (pulled_refl r Rh (conj RB RH))|].
    split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold cl_QJ, CLK. hred. fold p. fold n. fold i0. fold e0. repeat split; try reflexivity; ireg. }
    ma_close_imemc RT AF m c.
  - assert (K' : ir_bits r < code_bits (code_at s p (dec_idx1 n (ir_hold r)))) by (fold i0; fold e0; exact K).
    unfold hide in RH.
    eapply (clG_loop1 8%nat X s c r r rf Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]
      | unfold cl_L1, CLK; hred; fold p n; fold i0; fold e0; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact HREGS | apply pulled_refl; [exact Rh| exact (conj RB RH)] | lia | lia | exact HP | exact RN | exact CPO | exact K' | exact HD ].
    ma_close_imemc RT AF m c.
Qed.

Definition cl_NL (X : ictx) (s : inflate_state) (r1 r : iregs) (nd : Z) (q : iscrh) : Prop :=
  let e := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  h13 q = wz (il_NI (ix_L X) + ir_next r) /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h26 q = wz (ir_have r)
  /\ h31 q = wz (ir_bits r) /\ h29 q = wz (ir_bits r) /\ h23 q = wz (ir_hold r) /\ h19 q = wz nd /\ h30 q = wz (ir_have r1)
  /\ h14 q = wz (code_bits e) /\ h20 q = wz (code_w e ≫ 8) /\ h16 q = wz (is_have s) /\ CLK X s q.

Lemma clG_nloop16 : forall f X s c rb r1 r Σ q ms,
  ILOOPc RT (is_nlen s) (ir_bits rb) (ir_next r1) X (mkW s c rb) Σ PC_CL_H16 q ms ->
  cl_NL X s r1 r (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 2) q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r1 r -> 0 <= ir_have r1 < 2^31 -> 0 <= ir_bits r1 -> PATG X (mkW s c r) ->
  ir_in r1 = ir_in rb -> ir_out r1 = ir_out rb -> ir_ret r1 = ir_ret rb -> ir_put r1 = ir_put rb -> ir_left r1 = ir_left rb ->
  0 <= code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= 32 ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 2 ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 2 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGcq (is_nlen s) (ir_bits rb) (ir_next r1) X Σ s c rb
               (NEEDBITS_k f (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 2) (mkW s c r)) PC_CL_N16 (cl_QN X s r1)) ms.
Proof.
  induction f as [|f IH]; intros X s c rb r1 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL1 HAV1 HB1 HP EI EO ER EP EL RCB HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  apply (id : _ -> hide _) in Pwin.
  unfold cl_NL, CLK in HQ. hred_in HQ.
  destruct HQ as (E13 & E11 & E20 & E31 & E29 & E23 & E26 & E30 & E14 & E19 & E16 & (E5 & E7 & E12 & E15 & E17 & E1)). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. clear Fin Fout Fput Fret Fleft r9. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r1 r HPL1) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r1 r HPL1) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put rb) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI. pose proof (code_w_range e) as RW.
  assert (Fi : ir_in r = ir_in rb) by congruence. assert (Fo : ir_out r = ir_out rb) by congruence. assert (Fr : ir_ret r = ir_ret rb) by congruence.
  assert (Fp : ir_put r = ir_put rb) by congruence. assert (Fl : ir_left r = ir_left rb) by congruence.
  zhide. unfold PC_CL_H16.
  zstep. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f (code_bits e + 2) s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|].
      rewrite <- Fi, <- Fo, <- Fr, <- Fp, <- Fl in FRM. rewrite <- Fp in OUT. rewrite <- Fp in LOB.
      replace (il_NI (ix_L X) + ir_next r1 + ir_have r1) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh p n i e H0 PC1 PC2 PC3 PC4 PC5 HAV1 HB1; ma_close_imeml_C RT AF m c).
      all: ireg. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r1 r HREGS HB1 HPL1 ltac:(lia) ltac:(lia)) as (HREGS2 & HPL2 & E1 & E2 & E5' & E6' & E3 & E4 & E7' & E8 & E9 & RH2).
  pose proof (hold64_of_pull _ _ RH2 ltac:(lia)) as RH2'.
  pose proof (PATG_pulledA X s c r (pullr c r) HP (proj1 (proj2 (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia))))) as HP2.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH2.
  zs. zs. zs. br_true. zs. zs. br_true. zs.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y26 y28 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 y26 x26 x27 y28 x29 x30 x31) F (wz PC_CL_P16) fc rv mm ro)) end).
  { intros y26 y28. unfold PC_CL_P16. unfold iin in IN.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    unfold hide in RH2.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    zs. rewrite ?swrap32_small by lia. zs. zs.
    zstep. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 2) s c r) by lia.
      eapply (IH X s c rb r1 (pullr c r) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold cl_NL, CLK; hred; fold p n i e; repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia | pullr_rw c r; ireg ]
        | exact XO | exact HS | exact HREGS2 | exact HPL2 | exact HAV1 | exact HB1 | exact HP2 | exact EI | exact EO | exact ER | exact EP | exact EL | exact RCB
        | rewrite E6'; subst e i p n; lia | rewrite E6'; rewrite Nat2Z.inj_succ in Hf; subst e i p n; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 2) s c r) by lia. rewrite (Zg_infl_defs.NB_done f (code_bits e + 2) s c (pullr c r)) by (rewrite E6'; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA].
      -- unfold cl_QN, CLK. hred. fold p n i e. repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia | pullr_rw c r; ireg ]. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma clG_nloop17 : forall f X s c rb r1 r Σ q ms,
  ILOOPc RT (is_nlen s) (ir_bits rb) (ir_next r1) X (mkW s c rb) Σ PC_CL_H17 q ms ->
  cl_NL X s r1 r (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 3) q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r1 r -> 0 <= ir_have r1 < 2^31 -> 0 <= ir_bits r1 -> PATG X (mkW s c r) ->
  ir_in r1 = ir_in rb -> ir_out r1 = ir_out rb -> ir_ret r1 = ir_ret rb -> ir_put r1 = ir_put rb -> ir_left r1 = ir_left rb ->
  0 <= code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= 32 ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 3 ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 3 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGcq (is_nlen s) (ir_bits rb) (ir_next r1) X Σ s c rb
               (NEEDBITS_k f (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 3) (mkW s c r)) PC_CL_N17 (cl_QN X s r1)) ms.
Proof.
  induction f as [|f IH]; intros X s c rb r1 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL1 HAV1 HB1 HP EI EO ER EP EL RCB HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  apply (id : _ -> hide _) in Pwin.
  unfold cl_NL, CLK in HQ. hred_in HQ.
  destruct HQ as (E13 & E11 & E20 & E31 & E29 & E23 & E26 & E30 & E14 & E19 & E16 & (E5 & E7 & E12 & E15 & E17 & E1)). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. clear Fin Fout Fput Fret Fleft r9. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r1 r HPL1) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r1 r HPL1) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put rb) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI. pose proof (code_w_range e) as RW.
  assert (Fi : ir_in r = ir_in rb) by congruence. assert (Fo : ir_out r = ir_out rb) by congruence. assert (Fr : ir_ret r = ir_ret rb) by congruence.
  assert (Fp : ir_put r = ir_put rb) by congruence. assert (Fl : ir_left r = ir_left rb) by congruence.
  zhide. unfold PC_CL_H17.
  zstep. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f (code_bits e + 3) s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|].
      rewrite <- Fi, <- Fo, <- Fr, <- Fp, <- Fl in FRM. rewrite <- Fp in OUT. rewrite <- Fp in LOB.
      replace (il_NI (ix_L X) + ir_next r1 + ir_have r1) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh p n i e H0 PC1 PC2 PC3 PC4 PC5 HAV1 HB1; ma_close_imeml_C RT AF m c).
      all: ireg. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r1 r HREGS HB1 HPL1 ltac:(lia) ltac:(lia)) as (HREGS2 & HPL2 & E1 & E2 & E5' & E6' & E3 & E4 & E7' & E8 & E9 & RH2).
  pose proof (hold64_of_pull _ _ RH2 ltac:(lia)) as RH2'.
  pose proof (PATG_pulledA X s c r (pullr c r) HP (proj1 (proj2 (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia))))) as HP2.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH2.
  zs. zs. zs. br_true. zs. zs. br_true. zs.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y26 y28 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 y26 x26 x27 y28 x29 x30 x31) F (wz PC_CL_P17) fc rv mm ro)) end).
  { intros y26 y28. unfold PC_CL_P17. unfold iin in IN.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    unfold hide in RH2.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    zs. rewrite ?swrap32_small by lia. zs. zs.
    zstep. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 3) s c r) by lia.
      eapply (IH X s c rb r1 (pullr c r) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold cl_NL, CLK; hred; fold p n i e; repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia | pullr_rw c r; ireg ]
        | exact XO | exact HS | exact HREGS2 | exact HPL2 | exact HAV1 | exact HB1 | exact HP2 | exact EI | exact EO | exact ER | exact EP | exact EL | exact RCB
        | rewrite E6'; subst e i p n; lia | rewrite E6'; rewrite Nat2Z.inj_succ in Hf; subst e i p n; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 3) s c r) by lia. rewrite (Zg_infl_defs.NB_done f (code_bits e + 3) s c (pullr c r)) by (rewrite E6'; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA].
      -- unfold cl_QN, CLK. hred. fold p n i e. repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia | pullr_rw c r; ireg ]. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma clG_nloop18 : forall f X s c rb r1 r Σ q ms,
  ILOOPc RT (is_nlen s) (ir_bits rb) (ir_next r1) X (mkW s c rb) Σ PC_CL_H18 q ms ->
  cl_NL X s r1 r (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 7) q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r1 r -> 0 <= ir_have r1 < 2^31 -> 0 <= ir_bits r1 -> PATG X (mkW s c r) ->
  ir_in r1 = ir_in rb -> ir_out r1 = ir_out rb -> ir_ret r1 = ir_ret rb -> ir_put r1 = ir_put rb -> ir_left r1 = ir_left rb ->
  0 <= code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= 32 ->
  ir_bits r < code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 7 ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 7 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGcq (is_nlen s) (ir_bits rb) (ir_next r1) X Σ s c rb
               (NEEDBITS_k f (code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) + 7) (mkW s c r)) PC_CL_N18 (cl_QN X s r1)) ms.
Proof.
  induction f as [|f IH]; intros X s c rb r1 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms
    HL HQ XO HS HREGS HPL1 HAV1 HB1 HP EI EO ER EP EL RCB HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct (PATG_bufsA X s c r HP) as (Pin & Pin1 & Pout & Pout1).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_hasw] in Pwin.
  apply (id : _ -> hide _) in Pwin.
  unfold cl_NL, CLK in HQ. hred_in HQ.
  destruct HQ as (E13 & E11 & E20 & E31 & E29 & E23 & E26 & E30 & E14 & E19 & E16 & (E5 & E7 & E12 & E15 & E17 & E1)). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. clear Fin Fout Fput Fret Fleft r9. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r1 r HPL1) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r1 r HPL1) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put rb) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI. pose proof (code_w_range e) as RW.
  assert (Fi : ir_in r = ir_in rb) by congruence. assert (Fo : ir_out r = ir_out rb) by congruence. assert (Fr : ir_ret r = ir_ret rb) by congruence.
  assert (Fp : ir_put r = ir_put rb) by congruence. assert (Fl : ir_left r = ir_left rb) by congruence.
  zhide. unfold PC_CL_H18.
  zstep. br_cases K2.
  2:{
      assert (H0 : ir_have r = 0) by lia.
      rewrite (Zg_infl_defs.NB_dry f (code_bits e + 7) s c r) by lia.
      zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true.
      unfold hide in Pwin. unfold hide in RH.
      apply evt_done. right. exists r. split; [reflexivity|].
      rewrite <- Fi, <- Fo, <- Fr, <- Fp, <- Fl in FRM. rewrite <- Fp in OUT. rewrite <- Fp in LOB.
      replace (il_NI (ix_L X) + ir_next r1 + ir_have r1) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
      eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
      (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi AM IN' EUB SR LOB LIN Pin Pin1 Pwin PwbP Pout Pout1 Rp Rpl Rl HAV RB RH RBy Rn Rh Rnh p n i e H0 PC1 PC2 PC3 PC4 PC5 HAV1 HB1; ma_close_imeml_C RT AF m c).
      all: ireg. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r1 r HREGS HB1 HPL1 ltac:(lia) ltac:(lia)) as (HREGS2 & HPL2 & E1 & E2 & E5' & E6' & E3 & E4 & E7' & E8 & E9 & RH2).
  pose proof (hold64_of_pull _ _ RH2 ltac:(lia)) as RH2'.
  pose proof (PATG_pulledA X s c r (pullr c r) HP (proj1 (proj2 (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia))))) as HP2.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in RH2.
  zs. zs. zs. br_true. zs. zs. br_true. zs.
  destruct (xo_nich _ XO) as (pp & kk & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m pp kk HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - pp) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (pp + (il_NI (ix_L X) + ir_next r - pp)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y26 y28 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 y26 x26 x27 y28 x29 x30 x31) F (wz PC_CL_P18) fc rv mm ro)) end).
  { intros y26 y28. unfold PC_CL_P18. unfold iin in IN.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. clear RD. fold (iin m X) in IN. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    unfold hide in RH2.
    replace (arr_get (ic_input c) (ir_next r) * 2 ^ ir_bits r + ir_hold r) with (ir_hold (pullr c r)) by lia.
    zs. rewrite ?swrap32_small by lia. zs. zs.
    zstep. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 7) s c r) by lia.
      eapply (IH X s c rb r1 (pullr c r) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold cl_NL, CLK; hred; fold p n i e; repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia | pullr_rw c r; ireg ]
        | exact XO | exact HS | exact HREGS2 | exact HPL2 | exact HAV1 | exact HB1 | exact HP2 | exact EI | exact EO | exact ER | exact EP | exact EL | exact RCB
        | rewrite E6'; subst e i p n; lia | rewrite E6'; rewrite Nat2Z.inj_succ in Hf; subst e i p n; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f (code_bits e + 7) s c r) by lia. rewrite (Zg_infl_defs.NB_done f (code_bits e + 7) s c (pullr c r)) by (rewrite E6'; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA].
      -- unfold cl_QN, CLK. hred. fold p n i e. repeat split; first [ reflexivity | rewrite ?E1, ?E2, ?E6'; ireg | f_equal; lia | pullr_rw c r; ireg ]. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Lemma clG_lit : forall X s c r r1 Σ q ms,
  ILOOPc RT (is_nlen s) (ir_bits r) (ir_next r1) X (mkW s c r) Σ PC_CL_J q ms -> cl_QJ X s r1 q -> ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) ->
  ir_in r1 = ir_in r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_put r1 = ir_put r -> ir_left r1 = ir_left r ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= ir_bits r1 <= 63 -> 0 <= ir_hold r1 < 2^64 ->
  code_val (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) < 16 ->
  arr_len (is_lens s) = 320 -> 0 <= is_have s < is_nlen s + is_ndist s -> 257 <= is_nlen s <= 286 -> 1 <= is_ndist s <= 30 ->
  0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) -> 0 <= ir_have r1 < 2^32 -> 0 <= ir_next r1 ->
  let here := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  let s' := cl_lit s (code_val here) in let r' := ddrop r1 (code_bits here) in
  evt bsegs (fun ms' => exists q',
     if is_have s + 1 <? is_nlen s + is_ndist s
     then ILOOPc RT (is_nlen s) (ir_bits r') (ir_next r') X (mkW s' c r') Σ PC_CL_B q' ms' /\ CLB X s' r' (is_have s + 1) q'
     else ILOOPc RT (is_nlen s) (ir_bits r') (ir_next r') X (mkW s' c r') Σ PC_CL_X q' ms' /\ CLX X r' q') ms.
Proof.
  intros X s c r r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP
         EI EO ER EP EL RB1 RH1 V LL RHV RNL RND RPUT RHV1 RN1.
  unfold cl_QJ, CLK in HQ. hred_in HQ.
  destruct HQ as (E13 & E19 & E14 & E31 & E29 & E25 & E23 & E30 & E20 & E11 & E16 & (E5 & E7 & E12 & E15 & E17 & E1)). subst.
  iarm_openc HL. hred.
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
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
  unfold ilens, u16arr in Gl. pose proof (av16_zlength (is_lens s) 320 ltac:(lia)) as L16; let LP := fresh "LPz" in pose
    proof (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_dview.av16_zlength (is_lens s) 320
    ltac:(lia)) as LP.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI. pose proof (code_w_range e) as RW.
  assert (EV : wrap16 (code_val e) = code_val e) by (apply wrap16_id; lia).
  assert (RHV' : - 2^31 <= is_have s + 1 < 2^31) by lia. assert (RB' : - 2^31 <= ir_bits r1 - code_bits e < 2^31) by lia.
  zhide. unfold PC_CL_J. cbv zeta.

  zs. rewrite code_w_sh20. rewrite (Z.shiftr_div_pow2 (code_val e) 4) by lia. change (2 ^ 4) with 16. rewrite (Z.div_small (code_val e) 16) by lia.
  zs. rewrite code_w_val.
  zstep. br_false.

  zs. zs. br_true.
  zs. zs. if_false.
  zs. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.

  zs. br_true.
  zs. replace (is_have s ≪ 1) with (2 * is_have s) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
  zs.
  zstep. if_cases K; br_norm K; [clear K | exfalso; revert K; rewrite ?land_ones64_neg by lia; lia].

  zs. zs. zs. zs. zs. zs. if_false.

  zs. rewrite code_w_g63 by lia.
  zs. zs. rewrite subw_land64 by lia. replace (0 - - ir_bits r1) with (ir_bits r1) by lia.
  zs. rewrite code_w_sl48.
  zs.
  zs.

  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO.
  st16 Gl (is_lens s) 320 (il_As (ix_L X) + 168) (is_have s) (wrap16 (code_val e)) ltac:(rewrite EV; reflexivity).
  clear XOS XSEP.
  assert (ARR' : iarrs (cl_lit s (code_val e))) by (unfold iarrs in *; unfold cl_lit; ired; rewrite ?arr_len_set; exact ARR).
  clear ARR. rename ARR' into ARR.

  zs. zs. zs.
  zs. br_cases K.
  - replace (is_have s + 1 <? is_nlen s + is_ndist s) with true by (symmetry; apply Z.ltb_lt; lia).
    apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLB, CLK, cl_lit, ddrop. hred. ired. fold p n i e. rewrite ?(wrap32_id (ir_bits r1 - code_bits e)), ?(bv_swrap32_id (ir_bits r1 - code_bits e)) by lia. repeat split; try reflexivity; ireg. }
    unfold cl_lit; ired. unfold iset_have; ired. unfold iset_lens; ired. unfold ddrop; ired. fold p n i e. rewrite <- EP in OUT.
    rewrite ?(bv_swrap32_id (ir_bits r1 - code_bits e)), ?(wrap32_id (ir_bits r1 - code_bits e)) in FRM by lia.
    ma_close_imemc RT AF m c.
  - replace (is_have s + 1 <? is_nlen s + is_ndist s) with false by (symmetry; apply Z.ltb_ge; lia).
    zs. apply evt_done. eexists. split; [eapply ILOOPc_intro; try reflexivity; [| exact (AM _ MU WM)]|].
    2:{ unfold CLX, ddrop. hred. ired. fold p n i e. repeat split; try reflexivity; ireg. }
    unfold cl_lit; ired. unfold iset_have; ired. unfold iset_lens; ired. unfold ddrop; ired. fold p n i e. rewrite <- EP in OUT.
    rewrite ?(bv_swrap32_id (ir_bits r1 - code_bits e)), ?(wrap32_id (ir_bits r1 - code_bits e)) in FRM by lia.
    ma_close_imemc RT AF m c.
Qed.

Local Ltac nbg_site_tac k LOOPL X s c r r1 Σ HMEM HA RH Rh RB HREGS HP XO HS EI EO ER EP EL p n i e :=
  let K := fresh "K" in
  zs; zstep; br_cases K;
  [ rewrite (Zg_infl_defs.NB_done 8 (code_bits e + k) s c r1) by (subst e i p n; lia);
    zs; zs; apply evt_done; left; eexists r1, _; split; [reflexivity|];
    split; [eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]|];
    unfold cl_QN, CLK; hred; fold p n i e; repeat split; try reflexivity; ireg
  | zs; unfold hide in RH;
    eapply (LOOPL 8%nat X s c r r1 r1 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPc_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold cl_NL, CLK; hred; fold p n i e; repeat split; try reflexivity; ireg
      | exact XO | exact HS | exact HREGS | apply pulled_refl; [exact Rh| exact (conj RB RH)] | lia | lia | exact HP
      | exact EI | exact EO | exact ER | exact EP | exact EL | subst e i p n; lia | subst e i p n; lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; subst e i p n; lia ] ].

Lemma clG_need : forall X s c r r1 Σ q ms,
  ILOOPc RT (is_nlen s) (ir_bits r) (ir_next r1) X (mkW s c r) Σ PC_CL_J q ms -> cl_QJ X s r1 q -> ix_ok X -> IΣ RT X Σ ->
  REGS c r1 -> PATG X (mkW s c r1) ->
  ir_in r1 = ir_in r -> ir_out r1 = ir_out r -> ir_ret r1 = ir_ret r -> ir_put r1 = ir_put r -> ir_left r1 = ir_left r ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= ir_bits r1 ->
  code_bits (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) <= 32 ->
  16 <= code_val (code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1))) ->
  let here := code_at s (is_lencode s) (dec_idx1 (is_lenbits s) (ir_hold r1)) in
  evt bsegs (NBGcq (is_nlen s) (ir_bits r) (ir_next r1) X Σ s c r (NEEDBITS (code_bits here + cl_nb (code_val here)) (mkW s c r1)) (cl_pcx (code_val here)) (cl_QN X s r1)) ms.
Proof.
  intros X s c r r1 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP
         EI EO ER EP EL KB CB32 V16.
  unfold cl_QJ, CLK in HQ. hred_in HQ.
  destruct HQ as (E13 & E19 & E14 & E31 & E29 & E25 & E23 & E30 & E20 & E11 & E16 & (E5 & E7 & E12 & E15 & E17 & E1)). subst.
  destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r0 & j0 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islotsC in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. clear Fin Fout Fput Fret Fleft r0. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & PwbP & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwin, Pin, Pin1, Pout, Pout1.
  assert (RPUT : 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X))) by (rewrite <- EP, <- Pout; lia).
  assert (HAV : ir_have r1 < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof (Rin (ir_next r1)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r1 HREGS) as RH64.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.

  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  set (p := is_lencode s) in *. set (n := is_lenbits s) in *. set (i := dec_idx1 n (ir_hold r1)) in *. set (e := code_at s p i) in *.
  pose proof (code_val_range e) as RVAL. pose proof (code_bits_range e) as RBI. pose proof (code_w_range e) as RW.

  assert (GRAN : ir_have r1 = 1 -> exists b : byte,
     ov_read_bytes bsegs m (wz (Z.shiftr (il_NI (ix_L X) + ir_next r1) 3 + SHB)) 1 = Some [b] /\ bv_unsigned b < 8
     /\ (bv_unsigned b = 0 \/ (0 < bv_unsigned b /\ (il_NI (ix_L X) + ir_next r1) mod 8 < bv_unsigned b))).
  { intros H1. destruct (xo_nich _ XO) as (pp & k & INp & Hp1 & Hp2 & _).
    pose proof (proj2 (af_acc_live RT AF Σ m pp k HA ltac:(rewrite LV; exact INp))) as ACC.
    destruct (ACC (il_NI (ix_L X) + ir_next r1 - pp) ltac:(rewrite <- Pin in Hp1, Hp2; lia)) as (b & BY & SHOK). clear ACC.
    replace (pp + (il_NI (ix_L X) + ir_next r1 - pp)) with (il_NI (ix_L X) + ir_next r1) in BY, SHOK by lia.
    exists b. split; [| split; [destruct SHOK as [H|H]; lia| unfold sh_ok in SHOK; destruct SHOK as [H|H]; [left; exact H| right; lia]]].
    unfold shad in BY.
    exact (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r1) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r1) 3 + SHB)) BY eq_refl ltac:(lia)
                  ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)). }
  assert (BYTE : ir_have r1 = 1 -> ov_read_bytes bsegs m (wa (il_NI (ix_L X) + ir_next r1)) 1 = Some [Z_to_bv 8 (arr_get (ic_input c) (ir_next r1))]).
  { intros H1. pose proof IN as INu. unfold iin in INu. rewrite <- Pin in INu.
    assert (NXT : 0 <= ir_next r1 < arr_len (ic_input c)) by lia.
    exact (u8ro_read bsegs m _ _ (ir_next r1) _ (wa (il_NI (ix_L X) + ir_next r1)) INu (av8_nth _ _ _ NXT) ltac:(lia) eq_refl). }
  assert (NXT1 : 0 <= ir_next r1 <= arr_len (ix_input X)) by (rewrite <- Pin; lia).
  zhide. unfold PC_CL_J. cbv zeta.

  zs. rewrite code_w_sh20.
  assert (V4 : 0 < code_val e ≫ 4) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 4) with 16; Z.div_mod_to_equations; lia).
  pose proof (shiftr_le (code_val e) 4 ltac:(lia) ltac:(lia)) as V4'.
  zs. rewrite code_w_val.
  zstep. br_true.
  zs. zs. rewrite subw_land64 by lia. replace (0 - - ir_bits r1) with (ir_bits r1) by lia.
  rewrite Zg_infl_defs.NB_top.
  zstep. br_cases K16.
  {
    assert (V16' : code_val e = 16) by (clear - K16 RVAL; lia).
    unfold cl_nb, cl_pcx. rewrite V16'. cbn [Z.eqb Pos.eqb].
    nbg_site_tac 2 clG_nloop16 X s c r r1 Σ HMEM HA RH Rh RB HREGS HP XO HS EI EO ER EP EL p n i e. }
  zs. zstep. br_cases K17.
  {
    assert (N16 : (code_val e =? 16) = false) by (apply Z.eqb_neq; clear - K16 RVAL; lia). assert (N17 : (code_val e =? 17) = false) by (apply Z.eqb_neq; clear - K17 RVAL; lia).
    unfold cl_nb, cl_pcx. rewrite N16, N17.
    nbg_site_tac 7 clG_nloop18 X s c r r1 Σ HMEM HA RH Rh RB HREGS HP XO HS EI EO ER EP EL p n i e. }

  assert (V17' : code_val e = 17) by (clear - K16 K17 RVAL; lia).
  unfold cl_nb, cl_pcx. rewrite V17'. cbn [Z.eqb Pos.eqb].
  nbg_site_tac 3 clG_nloop17 X s c r r1 Σ HMEM HA RH Rh RB HREGS HP XO HS EI EO ER EP EL p n i e.
Qed.
End A_CL1G.
