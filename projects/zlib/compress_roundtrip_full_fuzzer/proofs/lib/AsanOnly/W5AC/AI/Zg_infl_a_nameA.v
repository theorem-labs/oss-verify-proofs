(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6a]                          NEW. inflate's NAME arm on the RT ASan image (rt131), at PATGz: the A twin of plain
                       , stated as        's r9b
                     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_defsLA.arm_stmtzA
                         (post IPOSTJ). COMMENT's twin
   (Zg_infl_a_commentA) with three differences:
   - FNAME is flags & 0x800 (byte 1, bit 3);
   - the header crc keeps shad(check) in the frame's junk slot spb + 8 (       ), not in slot 504;
   - the end (       ) reads slot 504 (shad(length)), length := 0, mode := COMMENT, and falls into COMMENT at        
     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_commentA.cmA_core). So NAME's
       states keep the fixed v504 (ILOOPk); the fall-through weakens to
     ILOOPkJ5.
   EXTRA's fall-through enters at         through nmA_core (ILOOPk). *)
(* [G1                   ] at 1.4 (lnk14): the header crc keeps shad(check) in junk slot spb + 0 (                   );
   the end (       ) reloads slot 488 = (As + 108) >> 3 as shad(length), so NAME's states keep the fixed v488 (ILOOPk,
   whose IMEMK fixes 488 and 504); the scan loop only needs 504 (       ) and runs at IMEMKJ5. *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.W5N.P.Zg_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5N.P.Zn_gzh_model.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_hdrJ5A.   (* [G1]
  v504 fixed *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_hcrcA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_commentA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zn_gzh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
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
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Notation wz := (Z_to_bv 64).
Local Notation pullr := RefInflateArmLib.pullr.
Import Z_infl_c_pure.
Definition PC_NM_L : Z := (symaddr (Symbols.Asan.s_inflate + 0x2700)%Z).
Definition PC_NM_X : Z := (symaddr (Symbols.Asan.s_inflate + 0x2818)%Z).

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
Section A_NAME.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Lemma nmA_loop : forall n X s c r Σ m q k l ms,
  ISTAT X m PC_NM_L q ms -> CMQ X r k q -> h11 q = wz (il_NI (ix_L X) + ir_next r + k) -> h12 q = wz (k + 1) ->
  0 <= k -> Z.of_nat n = ir_have r - k -> (0 < n)%nat ->
  IMEMKJ5 X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  is_head s = 0 ->
  let res := loopZ (Z.of_nat n) (Zn_gzh_kit.scan_step (ic_input c) (ir_next r) (ir_have r)) (k, l) in
  evt asegs (fun ms' => exists q', ISTAT X m PC_NM_X q' ms' /\ CMQ X r (fst res) q' /\ h22 q' = wz (snd res)) ms.
Proof.
  induction n as [|n IH]; intros X s c r Σ m [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] k l ms
    HL HQ E11 E12 Hk Hn Hpos HMEM HA XO HS HREGS Pin Pin1 Phd res; [lia|]. subst res.
  rewrite Nat2Z.inj_succ in *. rewrite loopZ_step by lia.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  rewrite (Zn_gzh_kit.scan_step_k (ic_input c) (ir_next r) (ir_have r) k l) by lia.
  unfold ISTAT in HL. subst ms.
  pose proof HQ as HQ0.
  unfold CMQ in HQ. hred_in HQ. destruct HQ as (E26 & E23 & E14 & E13 & E29 & E30 & E7 & E28 & E31 & E10 & E1 & E19 & E27 & E20).
  cbn [h11 h12] in E11, E12. subst. hred.
  pose proof HMEM as ((r0 & v488 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM.
  cbn [w_s w_c w_r] in *.
  assert (NXT : 0 <= ir_next r + k < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct (xo_nich _ XO) as (p & k0 & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k0 HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r + k - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r + k - p)) with (il_NI (ix_L X) + ir_next r + k) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r + k) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r + k) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zhide. unfold PC_NM_L.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  zs.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y12 y16 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 x15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz (symaddr (Symbols.Asan.s_inflate + 0x2714)%Z)) fc rv mm ro)) end).
  { intros y12 y16. unfold iin in IN.
    zs. zs. zs. zs. if_true. zs.   (* [G1] 1.4: ld a2,504(s1) first (frame slot 504 = head >> 3) *)
    pose proof (u8ro_read asegs m _ _ (ir_next r + k) _ (wa (il_NI (ix_L X) + ir_next r + k)) IN (av8_nth _ _ _ NXT) ltac:(lia)
                  ltac:(unfold wa; f_equal; lia)) as RD.
    zs. clear RD. zs.
    rewrite Phd. if_true. zs. zs. zs.
    rewrite <- Pin. set (v := arr_get (ic_input c) (ir_next r + k)) in *.
    assert (RV : 0 <= v < 256) by (subst v; exact (Rin (ir_next r + k))).
    rewrite (Zn_gzh_kit.bv8_lit v RV).
    br_cases K.
    - (* the byte is 0: the scan ends at copy k + 1 *)
      assert (V0 : v = 0) by (rewrite ?unsigned_lit in K by lia; lia).
      replace (negb (v =? 0) && (k + 1 <? ir_have r)) with false by (rewrite V0; reflexivity). cbv iota. cbn [fst snd].
      apply evt_done. eexists. split; [eapply ISTAT_intro; reflexivity|].
      split; [unfold CMQ; hred; repeat split; ireg| reflexivity].
    - assert (V1 : v <> 0) by (rewrite ?unsigned_lit in K by lia; lia).
      zs. zs. zs. br_cases K2; rewrite ?unsigned_lit in K2 by lia.
      + (* copy k + 1 below have: on *)
        replace (negb (v =? 0) && (k + 1 <? ir_have r)) with true
          by (symmetry; apply andb_true_intro; split; [apply negb_true_iff, Z.eqb_neq; exact V1| apply Z.ltb_lt; lia]).
        cbv iota. replace (Z.succ (Z.of_nat n) - 1) with (Z.of_nat n) by lia.
        eapply (IH X s c r Σ m (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (k + 1) v);
          [ eapply ISTAT_intro; reflexivity | unfold CMQ; hred; repeat split; ireg | hred; ireg | hred; ireg
          | lia | lia | lia | exact HMEM | exact HA | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | exact Phd ].
      + (* copy k + 1 = have: the end *)
        replace (negb (v =? 0) && (k + 1 <? ir_have r)) with false
          by (symmetry; apply andb_false_intro2, Z.ltb_ge; lia).
        cbv iota. cbn [fst snd].
        zs. apply evt_done. eexists. split; [eapply ISTAT_intro; reflexivity|].
        split; [unfold CMQ; hred; repeat split; ireg| reflexivity]. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r + k) 7) with ((il_NI (ix_L X) + ir_next r + k) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.
Definition nm_resA (s : inflate_state) (c : icall) (r : iregs) (copy len : Z) : ares unit :=
  if negb (len =? 0) then ALeave (mkW (cm_s1 s c r copy) c (cm_r1 r copy))
  else arm_COMMENT (mkW (iset_mode (iset_length (cm_s1 s c r copy) 0) COMMENT) c (cm_r1 r copy)).

Definition PC_NM_S : Z := (symaddr (Symbols.Asan.s_inflate + 0x26e8)%Z).

Lemma nmA_scan : forall X s c r Σ q ms copy len,
  ILOOPk RT X (mkW s c r) Σ PC_NM_S q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) -> h13 q = wz (Z.shiftr (il_As (ix_L X) + 28) 3 + SHB) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = NAME -> 0 < ir_have r ->
  scan_zero (ic_input c) (ir_next r) (ir_have r) = (copy, len) ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (nm_resA s c r copy len) ms' /\ LINV X (wof (nm_resA s c r copy len))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms copy len HL HH E26 E13 XO HS HREGS HP HM HHV ESZ.
  pose proof HP as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  pose proof (Zn_gzh_kit.scan_range (Z.to_nat (ir_have r)) (ic_input c) (ir_next r) (ir_have r) 0 0 ltac:(lia) ltac:(lia) HAV ltac:(lia)) as SRc.
  pose proof (Zn_gzh_kit.scan_snd_range (Z.to_nat (ir_have r)) (ic_input c) (ir_next r) (ir_have r) 0 0 Rin ltac:(lia)) as SNc.
  rewrite Z2Nat.id in SRc, SNc by lia. rewrite <- Zn_gzh_kit.scan_zero_eq, ESZ in SRc, SNc. cbn [fst snd] in SRc, SNc.
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h13 h26] in E13, E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_W_client RT X Σ XO HS)]. }
  unfold hc_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_NM_S.
  (* [G1] 1.4        ..              ; sll/srl a4; li a2; mv a1,s10; sd s10,496(s1) *)
  zs. zs. zs. zs. zs. zs.
  replace (Z.land (ir_have r) 4294967295) with (ir_have r) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HMc : IMEMKJ5 X (mkW s c r) mc) by (ma_close_imemkJ5 RT AF m c);
    pose proof (AM mc MU WM) as HAc end.
  eapply evt_cut.
  { eapply (nmA_loop (Z.to_nat (ir_have r)) X s c r Σ _ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) 0 0);
      [ eapply ISTAT_intro; reflexivity | unfold CMQ; hred; repeat split; ireg | hred; ireg | hred; ireg
      | lia | lia | lia | exact HMc | exact HAc | exact XO0 | exact HS | exact HREGS0 | exact Pin | exact Pin1 | exact Phd ]. }
  cbv zeta. rewrite Z2Nat.id by lia. rewrite <- Zn_gzh_kit.scan_zero_eq, ESZ. cbn [fst snd].
  intros ms1 ([y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y24 y26 y27 y28 y29 y30 y31 F1 fc1] & HL1 & HQ1 & E22').
  unfold ISTAT in HL1. subst ms1. unfold CMQ in HQ1. hred_in HQ1. cbn [h22] in E22'.
  destruct HQ1 as (Q26 & Q23 & Q14 & Q13 & Q29 & Q30 & Q7 & Q28 & Q31 & Q10 & Q1 & Q19 & Q27 & Q20). subst.
  hred.
  unfold PC_NM_X.
  zs. zs. if_true.
  rd_subA GA 28%nat 1%nat 1%nat. zs. clear RD.
  zs.
  rewrite (Zn_gzh_kit.byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).
  zs.   (* [G1] 1.4:                 right after the and *)
  assert (REGS1 : REGS c (cm_r1 r copy)).
  { clear - HREGS0 SRc HAV. destruct HREGS0 as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
    unfold cm_r1, REGS. ired. rewrite wrap32_id by lia.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [split; assumption|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (EH1 : ir_have (cm_r1 r copy) = ir_have r - copy) by (unfold cm_r1; ired; apply wrap32_id; lia).
  unfold nm_resA, cm_s1, hcrc_on. rewrite W4. cbn [Z.eqb negb andb].
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
  - (* no header crc: on to the byte test (       ) *)
    if_true.
    zs. br_cases KL; rewrite ?unsigned_lit in KL by lia.
    +
      replace (negb (len =? 0)) with false by (rewrite KL; reflexivity). cbv iota.
      zs. zs. zs. zs. zs. if_true.   (* [G1] 1.4: subw, then ld 488 / add / lb / beqz (or the leave        ); no ld s6,456 *)
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
      zs.
      zs. zs. if_true. zs. zs.
      zs. clear SEPNI SEPNO XOS XIS XSEP.
      eapply (cmA_core RT AF X (iset_mode (iset_length s 0) COMMENT) c (cm_r1 r copy) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
      * eapply ILOOPkJ5_intro; ired; try reflexivity; [ma_close_imemkJ5 RT AF m c| exact (AM _ MU WM)].
      * unfold hhome; hred; rewrite EH1; unfold cm_r1; ired; repeat split; ireg.
      * hred; unfold cm_r1; ired; ireg.
      * exact XO0.
      * exact HS.
      * exact REGS1.
      * unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
      * reflexivity.
    +
      replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact KL). cbv iota.
      zs.
      zs. zs. zs. zs. zs. if_true.   (* [G1] 1.4: subw, then ld 488 / add / lb / beqz (or the leave        ); no ld s6,456 *)
      apply evt_done. split.
      * cbn [IPOSTJ]. eapply ILEAVE_intro; ired; rewrite ?EH1; unfold cm_r1; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        ma_close_imemlJ RT AF m c.
      * cbn [wof]. unfold hide in Pisr. right; right. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity
          | left; rewrite HM; unfold NAME, FLAGS, HCRC; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
  -
    if_false.
    zs. zs. zs. zs. zs. if_true.
    rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD.
    zs. rewrite ?zx8_litA by lia. rewrite ?(Z.mod_small (is_wrap s) (2^8)) by lia. rewrite ?W4. zs.
    if_false.
    zs. zs. zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs.
    pose proof Rnh as Rnh'. rewrite Pin in Rnh'.
    assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) copy))) = copy).
    { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
    destruct (xo_nich _ XO) as (pi & ki & INp & Hp1 & Hp2 & _).
    pose proof (xo_is _ XO) as XIS0. unfold
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XIS0.
    pose proof (proj1 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNI0.
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      lazymatch type of MU with munch ?W _ _ =>
        pose proof (proj2 (af_acc_live RT AF Σ mc pi ki (AM mc MU WM) ltac:(rewrite LV; exact INp))) as ACC;
        pose proof (acc_sub asegs mc pi ki (il_NI (ix_L X) + ir_next r) copy ACC ltac:(lia) ltac:(lia)) as ACCi; clear ACC;
        pose proof IN as INc; unfold iin in INc;
        apply (u8ro_transport asegs W m mc) in INc; [| exact MU | rewrite av8_length, Z2Nat.id by lia; cbn [disjoint_from]; lia ];
        fold (iin mc X) in INc
      end end.
      pose proof (iin_slice_bytesA _ X (ir_next r) copy INc ltac:(lia) ltac:(lia) ltac:(lia)) as BY.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        apply (CrcA_wrap.crc32_specA RT AF Σ (ix_lo X) (is_check s) (il_NI (ix_L X) + ir_next r) (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) copy)));
        [ assumption
        | exact (af_client_consts RT AF Σ mc (AM mc MU WM))
        | exact (AM mc MU WM)
        | rewrite SP0; lia
        | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
        | rewrite EUB; unfold CrcA_kit.ZA_CRC32_STACK; lia
        | rewrite EUB; unfold USTACK_TOP; lia
        | lia | lia | rewrite LSL; lia | rewrite LSL; lia | left; rewrite LSL; lia
        | exact BY | rewrite LSL; exact ACCi
        | reflexivity | reflexivity | rewrite LSL; reflexivity ] end. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MUa & WMa & MI1 & STK1).
    rewrite EUB in MUa, STK1.
    rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflate + 0x2884)%Z)) by lia.
    lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m3 MUa WMa end. clear MUa WMa.
    rewrite (map_unsigned_bytesA (arr_slice (ix_input X) (ir_next r) copy)).
    2:{ apply Forall_forall. intros b Hb. eapply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact Hb].
      intros i _. rewrite <- Pin. exact (Rin i). }
    rewrite <- Pin.
    assert (EC : forall k l, icrc32_upd k l = crc32_upd k l) by reflexivity. rewrite !EC.
    assert (CKR : 0 <= crc32_upd (is_check s) (arr_slice (ic_input c) (ir_next r) copy) < 2^32).
    { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range. intros
      b Hb.
      eapply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.arr_slice_In; [|exact
        Hb]. intros i _. exact (Rin i). }
    zs. zs. zs. if_true.
    zs.
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs. clear SEPNI SEPNO XOS XIS XSEP.
    zs. zs. zs. zs. zs. zs. zs.
    zs. br_cases KL; rewrite ?unsigned_lit in KL by lia.
    + replace (negb (len =? 0)) with false by (rewrite KL; reflexivity). cbv iota.
      zs. zs. zs. zs. zs. if_true.   (* [G1] 1.4: subw, then ld 488 / add / lb / beqz (or the leave        ); no ld s6,456 *)
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
      zs.
      zs. zs. if_true. zs. zs.
      zs. clear SEPNI SEPNO XOS XIS XSEP.
      eapply (cmA_core RT AF X _ c (cm_r1 r copy) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
      * eapply ILOOPkJ5_intro; ired; try reflexivity; [ma_close_imemkJ5 RT AF m c| exact (AM _ MU WM)].
      * unfold hhome; hred; rewrite EH1; unfold cm_r1; ired; repeat split; ireg.
      * hred; unfold cm_r1; ired; ireg.
      * exact XO0.
      * exact HS.
      * exact REGS1.
      * unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
          | right; right; exact GZ| exact CKR| reflexivity..| exact Pisr].
      * reflexivity.
    + replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact KL). cbv iota.
      zs.
      zs. zs. zs. zs. zs. if_true.   (* [G1] 1.4: subw, then ld 488 / add / lb / beqz (or the leave        ); no ld s6,456 *)
      apply evt_done. split.
      * cbn [IPOSTJ]. eapply ILEAVE_intro; ired; rewrite ?EH1; unfold cm_r1; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        ma_close_imemlJ RT AF m c.
      * cbn [wof]. unfold hide in Pisr. right; right. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity
          | left; ired; rewrite HM; unfold NAME, FLAGS, HCRC; lia
          | right; right; exact GZ| exact CKR| reflexivity..| exact Pisr].
Qed.
Lemma nmA_core : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_NAME q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = NAME ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_NAME (mkW s c r)) ms' /\ LINV X (wof (arm_NAME (mkW s c r)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP HM.
  pose proof HP as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_W_client RT X Σ XO HS)]. }
  unfold hc_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_NAME.
  zs. zs. zs. zs. if_true.
  rd_subA GA 28%nat 1%nat 1%nat. zs. clear RD.
  zs. rewrite (Zn_gzh_kit.byte1_eq (is_flags s) 3 8 2048) by (reflexivity || lia).
  zs.
  destruct (Z.eqb_spec (Z.land (is_flags s) 2048) 0) as [F0|F1].
  - (* FNAME off: head NULL, length := 0, mode := COMMENT (       ), into COMMENT *)
    rewrite (arm_NAME_skip_run s c r F0). if_false.
    zs. zs. zs. zs. if_true. zs. zs. rewrite Phd. if_true.   (* [G1] 1.4                        first *)
    zs. zs. zs. zs. if_true.
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs.
    zs. zs. if_true. zs. zs.
    zs. clear SEPNI SEPNO XOS XIS XSEP.
    eapply (cmA_core RT AF X (iset_mode (iset_length s 0) COMMENT) c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPkJ5_intro; ired; try reflexivity; [ma_close_imemkJ5 RT AF m c| exact (AM _ MU WM)].
    + unfold hhome; hred; repeat split; ireg.
    + hred; ireg.
    + exact XO0.
    + exact HS.
    + exact HREGS0.
    + unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
    + reflexivity.
  - (* FNAME on *)
    if_true.
    zs. br_cases KH; rewrite ?unsigned_lit in KH by lia.
    + destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:ESZ.
      rewrite (arm_NAME_scan_run s c r copy len F1 KH ESZ). fold (nm_resA s c r copy len).
      eapply (nmA_scan X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ copy len);
        [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold hhome; hred; repeat split; reflexivity
        | hred; reflexivity | hred; reflexivity
        | exact XO0 | exact HS | exact HREGS0 | exact HP | exact HM | lia | exact ESZ ].
    + rewrite (arm_NAME_dry_run s c r F1 KH).
      zs. zs. zs. zs. zs. if_true.
      apply evt_done. split; [| cbn [wof]; right; right; exact HP].
      cbn [IPOSTJ]. eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMK; [exact HMEM| reflexivity..]| exact HA].
Qed.

Lemma arm_NAME_okzA : forall flush, arm_stmtzA RT flush NAME PC_NAME arm_NAME.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_NAME _ _ _ _ ms HL) as (q & HQ & _ & _ & _ & E26 & HH).
  exact (nmA_core X s c r Σ q ms (ILOOPk_of_ILOOPh RT _ _ _ _ _ _ HQ) HH E26 XO HS HREGS HP HM).
Qed.
End A_NAME.
