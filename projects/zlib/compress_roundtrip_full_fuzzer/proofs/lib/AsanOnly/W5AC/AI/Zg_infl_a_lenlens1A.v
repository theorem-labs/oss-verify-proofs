(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* reloc_lits: moved to the unpatched link (v14-asan-dry) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lenlens1A.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (8) *)
(* w5a-carry (            ):
  A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lenlens1A.v, source md5
  , mover md5                                  *)
(* reloc-w5rta 7da42d8322a371e12bd7bf37c020e048 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.P.Z_infl_a_lenlens1.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_TABLE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateA_LENLENS1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateA_LENLENS2.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_matchA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_dist1A.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_distA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_lenextA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Z_infl_a_tableA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_t_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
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

Definition PC_LL1_H : Z := 0x9fe88.
Definition PC_LL1_P : Z := 0x9fea8.
Definition PC_LL1_B : Z := 0x9fec0.
Definition PC_LL1_O : Z := 0x9fedc.
Definition PC_LL2 : Z := 0xa05f4.

Local Ltac sp_c1 :=
  repeat match goal with
         | H : _ \/ _ |- _ => clear H
         | H : ~ _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         end.
Local Ltac sp_c2 :=
  repeat match goal with
         | H : _ <> _ |- _ => clear H
         | H : _ <-> _ |- _ => clear H
         | H : _ = _ \/ _ |- _ => clear H
         | H : _ \/ _ = _ |- _ => clear H
         end.
Local Ltac Lia.lia ::=
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_c2; Zify.zify; xlia Lia.zchecker ]
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_neg;
                  Zify.zify; xlia Lia.zchecker
                | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.zify_prune_plain;
                  Zify.zify; xlia Lia.zchecker
                | Zify.zify; xlia Lia.zchecker ] ].
Local Ltac sp_sep :=
  lazymatch goal with
  | XO : ix_ok ?X, XSt : ix_lo ?X + _ <= _ /\ _, XLay : 0 < il_S _ /\ _, XAs : 0 < il_As _ /\ _, XNo : 0 < il_NO _ /\ _,
    XNi : (0 < il_NI _ \/ _) /\ _, SEPNI : il_S _ + 112 <= il_NI _ \/ _, SEPNO : il_S _ + 112 <= il_NO _ \/ _,
    XSEP : (il_S _ + 112 <= il_As _ \/ _) /\ _ |- _ =>
      let A1 := fresh "A" in let A2 := fresh "A" in
      pose proof (xo_os _ XO) as A1; pose proof (xo_is _ XO) as A2; hnf in A1; hnf in A2;
      clear - XSt XLay XAs XNo XNi SEPNI SEPNO XSEP A1 A2;
      repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia ]
  end.
Local Ltac islia ::=
  first [ exact I
        | solve [ sp_sep ]
        | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].
Ltac st16 ARR a n A idx v EQ :=
  let SOK := fresh "SOK" in
  pose proof (u16arr_store_ok asegs _ A (av16 a n) idx (wa (A + 2 * idx)) ARR ltac:(rewrite av16_length; lia) eq_refl) as SOK;
  zstep;
  lazymatch goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem ?m0 ?a0 (le2 ?w)) _) =>
      let E := addr_expr a0 in
      let ARR' := fresh "ARRn" in
      pose proof (av16_write asegs m0 A a n idx w v ARR ltac:(lia) ltac:(lia) ltac:(EQ)) as ARR';
      unfold u16arr in ARR';
      replace (A + 2 * idx) with E in ARR' by lia;
      let LN := fresh "L16" in pose proof (av16_zlength (arr_set a idx v) n ltac:(lia)) as LN;
      let LA := fresh "LNA" in pose proof (arr_len_set a idx v) as LA;
      clear ARR; store_done; try clear SOK; rename ARR' into ARR
  end.

Section A_LENLENS1.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* [A14] g-residue 11-11: 1.4's LENLENS (       ) loads the lens base into t2 (ld t2,400(s1)) and keeps it there
   through LL1 and LL2 (1.3.1 loaded it into a7 each step), and keeps the shadow of &have in s7 (1.3.1 s5).  So the
   arm's predicates hold every home but t2's (hhome7) and pin t2 = lens and s7 = shadow(have) *)
Definition hhome7 (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h28 q = wz (il_As (ix_L X) + 28)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r).

Definition ll1_Q (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  hhome7 X r q /\ h7 q = wz (il_As (ix_L X) + 168)
  /\ h11 q = wz (ZA_ORDER + 2 * is_have s) /\ h14 q = wz (ZA_ORDER + 2 * is_have s) /\ h15 q = wz (is_ncode s - is_have s)
  /\ h16 q = wz (is_have s + 1) /\ h13 q = wz (is_ncode s) /\ h6 q = wz (il_As (ix_L X) + 156) /\ h23 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)
  /\ h26 q = wz (il_NI (ix_L X) + ir_next r).

Lemma llA_entry : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LENLENS q ms -> hhome X r q -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> PATG X (mkW s c r) -> 0 <= is_have s < is_ncode s -> is_ncode s <= 19 -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' => exists q', ILOOPk RT X (mkW s c r) Σ PC_LL1_H q' ms' /\ ll1_Q X s r q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HP RH RN RPUT.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_LENLENS.
  
  zs. zs. zs. zs. zs. if_true.
  zs. zs. zs. zs. zs. zs. zs. if_true.
  zs. zs. br_false.
  zs. zs. zs. zs. zs. zs. zs.
  replace (is_have s ≪ 1 + 146432) with (ZA_ORDER + 2 * is_have s) by (rewrite Z.shiftl_mul_pow2 by lia; unfold ZA_ORDER; lia).
  apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
  2:{ unfold ll1_Q, hhome7. hred. repeat split; try reflexivity; ireg. }
  ma_close_imemk RT AF m c.
Qed.

Lemma llA1_head : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_LL1_H q ms -> ll1_Q X s r q -> ix_ok X -> IΣ RT X Σ -> Zg_infl_c_kit.DREGSg c r ->
  (forall i, 0 <= arr_get (ic_input c) i < 256) -> PATG X (mkW s c r) -> 0 <= ir_put r <= Z.of_nat (length (ix_rest0 X)) ->
  evt asegs (fun ms' =>
    (exists r1 q1, NEEDBITS 3 (mkW s c r) = ARun tt (mkW s c r1)
                   /\ ((r1 = r /\ 3 <= ir_bits r) \/ (r1 = pullr c r /\ 0 < ir_have r /\ ir_bits r < 3 <= ir_bits r + 8))
                   /\ ILOOPk RT X (mkW s c r1) Σ PC_LL1_B q1 ms' /\ ll1_Q X s r1 q1)
    \/ (exists r1, NEEDBITS 3 (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ r1 = pullr c r) /\ ILEAVE RT X (mkW s c r1) Σ ms')) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS DR Rin HP RPUT.
  unfold ll1_Q, hhome7 in HQ. hred_in HQ. destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29) & E7 & E11 & E14 & E15 & E16 & E13 & E6 & E26 & E26n).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  destruct DR as (Rn & [Rh HAV] & Rnh & RB & RH).
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  pose proof (Rin (ir_next r)) as RBy.
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  apply (id : _ -> hide _) in RH. clear Rin.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide. unfold PC_LL1_H.
  zs. zs. br_cases K.
  -
    apply evt_done. left. eexists r, _. split; [|split; [|split]].
    + apply nb_enough. lia.
    + left. split; [reflexivity| lia].
    + eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA].
    + unfold ll1_Q, hhome7. hred. repeat split; reflexivity.
  - zs. br_cases K2.
    2:{
        assert (H0 : ir_have r = 0) by lia.
        (* [A14] 1.4's leave stub (       ) tests the shadow with beqz, taken = on to PC_LEAVE *)
        zs. zs. zs. zs. zs. if_true.
        apply evt_done. right. exists r. split; [|split].
        * apply nb_dry; lia.
        * left. reflexivity.
        * eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMK; [exact HMEM| reflexivity..]| exact HA]. }

    assert (H1 : 0 < ir_have r) by lia.
    assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
    destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
    pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
    destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
    replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
    assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
    unfold shad in BY.
    pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                  ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
    clear Hp1 Hp2 INp.
    zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
    with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
      lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
        assert (REST : forall y12 y17 : word,
          evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 x15 x16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LL1_P) fc rv mm ro)) end).
    { intros y12 y17. unfold PC_LL1_P. unfold iin in IN. pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
      pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
      zs. clear RD. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia. rewrite lor8_small by lia.
      
      apply evt_done. left. eexists (pullr c r), _. split; [|split; [|split]].
      * apply Zg_infl_defs.nbG_pull_ok; lia.
      * right. split; [reflexivity| lia].
      * unfold hide in RH. eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)].
        unfold pullr. ired. ma_close_imemk RT AF m c.
      * unfold hide in RH. unfold ll1_Q, hhome7. hred. pullr_rw c r. repeat split; ireg. }
    zs. destruct SHOK as [G0 | (G1 & G2)].
    + rewrite G0. if_false. apply REST.
    + ifT. zs. zs.
      replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
      ifT_s. apply REST.
Qed.

Definition LL2Q (X : ictx) (s : inflate_state) (r : iregs) (q : iscrh) : Prop :=
  hhome7 X r q /\ h7 q = wz (il_As (ix_L X) + 168)
  /\ h13 q = wz (is_have s) /\ h6 q = wz (il_As (ix_L X) + 156) /\ h23 q = wz (Z.shiftr (il_As (ix_L X) + 156) 3 + SHB)
  /\ h26 q = wz (il_NI (ix_L X) + ir_next r).

Definition ll_W (X : ictx) : list ivl :=
  [(ix_spb X, ix_spb X + 536); (il_As (ix_L X), il_As (ix_L X) + 808); (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))].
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
  evt asegs (fun ms' => exists q',
     if is_ncode s - is_have s - 1 =? 0
     then ILOOPk RT X (mkW (ll_s s (ir_hold r)) c (ll_r r)) Σ PC_LL2 q' ms' /\ LL2Q X (ll_s s (ir_hold r)) (ll_r r) q'
     else ILOOPk RT X (mkW (ll_s s (ir_hold r)) c (ll_r r)) Σ PC_LL1_H q' ms' /\ ll1_Q X (ll_s s (ir_hold r)) (ll_r r) q') ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HP LL RHV RNC RB RH RPUT.
  unfold ll1_Q, hhome7 in HQ. hred_in HQ. destruct HQ as ((E1 & E10 & E30 & E31 & E28 & E19 & E27 & E20 & E29) & E7 & E11 & E14 & E15 & E16 & E13 & E6 & E26 & E26n).
  subst. destruct HL as (m & -> & HMEM & HA). hred.
  pose proof HMEM as ((r9 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (_ & Pwb & _ & _ & _ & Pwin & Pin & Pin1 & Pout & Pout1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw] in Pwb, Pwin, Pin, Pin1, Pout, Pout1.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (munch_refl (ll_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  assert (AM : forall m', munch (ll_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ll_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_llW X Σ XO HS)]. }
  unfold ll_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  unfold ilens, u16arr in Gl. pose proof (av16_zlength (is_lens s) 320 ltac:(lia)) as L16.
  pose proof (order_lt19 (is_have s) ltac:(lia)) as ROR. set (od := arr_get order_a (is_have s)) in *.
  assert (EV : wrap16 (BITSv (ir_hold r) 3) = Z.land (ir_hold r) 7) by (rewrite wrap16_bits3 by lia; rewrite RefInflateArmLib.land7_mod; reflexivity).
  pose proof (RefInflateArmLib.land7_range (ir_hold r)) as R7.
  zhide. unfold PC_LL1_B. unfold ZA_ORDER in *.
  zs. zs. if_false.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO. zs.
    clear XOS XSEP.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m1 _) =>
    destruct (order_granule RT AF Σ m1 (is_have s) (AM m1 MU WM) ltac:(lia)) as (b & RD & BB & SHOK) end.
  unfold ZA_ORDER in RD, SHOK.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y12 y17 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 x15 x16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_LL1_O) fc rv mm ro)) end).
  { intros y12 y17. unfold PC_LL1_O.
    lazymatch goal with MI' : mem_inv asegs ?m1 |- _ =>
      pose proof (order_rdA m1 (is_have s) (wa (ZA_ORDER + 2 * is_have s)) MI' ltac:(lia) eq_refl) as RD end.
    fold od in RD. unfold ZA_ORDER in RD. zs. rewrite (zx16_small od) by lia. clear RD.
    zs. replace (od ≪ 1) with (2 * od) by (rewrite Z.shiftl_mul_pow2 by lia; lia). zs.
    zs. zs. zs. zs. if_false.
    zs. zs. zs. zs. zs. zs.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
    st16 Gl (is_lens s) 320 (il_As (ix_L X) + 168) od (Z.land (ir_hold r) 7) ltac:(reflexivity).
    clear XOS XSEP.
    zs.
    assert (ARR' : iarrs (ll_s s (ir_hold r))) by (unfold iarrs in *; unfold ll_s; ired; rewrite ?arr_len_set; exact ARR).
    clear ARR. rename ARR' into ARR.
    zs. br_cases K.
    -
      replace (is_ncode s - is_have s - 1 =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold ll1_Q, hhome7, ll_s, ll_r, ZA_ORDER. hred. ired. rewrite (wrap32_id (is_have s + 1)) by lia. repeat split; try reflexivity; ireg. }
      unfold ll_s; ired. unfold iset_lens; ired. unfold ll_r; ired. unfold irset_hold; ired. rewrite <- EV in Gl. ma_close_imemk RT AF m c.
    -
      replace (is_ncode s - is_have s - 1 =? 0) with true by (symmetry; apply Z.eqb_eq; lia).
      zs. apply evt_done. eexists. split; [eapply ILOOPk_intro; try reflexivity; [| exact (AM _ MU WM)]|].
      2:{ unfold LL2Q, hhome7, ll_s, ll_r. hred. ired. rewrite (wrap32_id (is_have s + 1)) by lia. repeat split; try reflexivity; ireg. }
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
  evt asegs (LL1POST X Σ (lenlens_while1 k (mkW s c r))) ms.
Proof.
  induction k as [|k IH]; intros X s c r Σ q ms HL HQ XO HS DR Rin HP HM LL RHV RNC RK RPUT; [cbn [Z.of_nat] in RK; lia|].
  rewrite lenlens_while1_S. replace (is_have s <? is_ncode s) with true by (symmetry; apply Z.ltb_lt; lia).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POBY).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (Pf0 : Zg_infl_defs.FLW (is_wrap s) (is_flags s) (is_check s)) by (destruct Pfl as [Pf|(Pf & [E|E] & _)]; [exact Pf| |]; rewrite HM in E; discriminate E).
  eapply evt_cut; [exact (llA1_head X s c r Σ q ms HL HQ XO HS DR Rin HP RPUT)|].
  intros ms1 [(r1 & q1 & EN & HR1 & HJ & HQ1)|(r1 & EN & HR1 & HLV)].
  2:{ rewrite EN. cbn [LL1POST]. apply evt_done. split; [exact HLV|].
      destruct HR1 as [->| ->]; [exact HP| eapply Zg_infl_defs.PATG_regs; [exact HP| reflexivity..]]. }
  rewrite EN.
  destruct (Zg_infl_c_kit.DREGSg_nb c r r1 3 DR Rin ltac:(lia) HR1) as (DR1 & RB3 & EI & EO & ER & EP & EL).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply Zg_infl_defs.PATG_regs; [exact HP| assumption..]).
  pose proof (Zg_infl_c_kit.DREGSg_hold64 c r1 DR1) as RH1. pose proof DR1 as (_ & _ & _ & RB1 & _).
  assert (HP2 : PATG X (mkW (ll_s s (ir_hold r1)) c (ll_r r1))).
  { eapply Zg_infl_defs.PATG_step; [exact HP1| reflexivity| reflexivity| reflexivity| first [exact Pf0| left; exact Pf0]| unfold ll_s; cbn [is_mode iset_have iset_lens]; rewrite HM; unfold LENLENS, FLAGS, HCRC; lia
                      | reflexivity..| |exact Pisr].
    unfold ll_s, ll_r. cbn [is_mode iset_have iset_lens ir_put irset_bits irset_hold]. rewrite HM. reflexivity. }
  eapply evt_cut; [exact (llA1_body X s c r1 Σ q1 ms1 HJ HQ1 XO HS HP1 LL RHV RNC ltac:(lia) RH1 ltac:(rewrite EP; lia))|].
  intros ms2 (q2 & H2).
  assert (EH' : is_have (ll_s s (ir_hold r1)) = is_have s + 1) by (unfold ll_s; cbn [is_have iset_have]; apply wrap32_id; lia).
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
