(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* unit-d            (header row 5, route (S)+(Z),           s1): inflate's NAME arm on the RT-both image
   (compress_roundtrip_full_fuzzer_both, listing                                       ), at PATGz, over             's
   n = 0-merged W5BR/AI clones. The plan is A's W5AC/AI/Zg_infl_a_nameA (md5         ); the B code differs, so the proof
   body is B's own; the scan is COMMENT's (unit-d's W5BC/AI/Zg_infl_a_commentA) at NAME's PCs. The import block is
   unit-d's W5BC/AI/Zg_infl_a_hcrcA's (header row 3). The statement is arm_stmtzA.
   -         (nmB_core, from B's IMEM: NAME reads slots 536 and 512 as live values): flags (slot 448), its shadow (a3 :=
     its address, kept), byte 1, FNAME (flags & 0x800): off -> head's shadow, head NULL, s6 := next (       ), the tail;
     on -> have spilled to slot 240, then no input -> the leave (       ), some -> the scan;
   -         (nmB_scan): bits spilled to slot 328, UBSan's NULL test of next, the zero scan (nmB_loop at        ); flags'
     shadow, FHCRC: wrap's shadow and byte, t4 to slot 24, shad(check) to slot 16, crc32(check, next, copy)
     (CrcB_wrap.crc32_specB_iface), check := the crc, ra / t4 back; the last byte: not zero -> the leave (       ),
     zero -> have -= copy, the tail;
   - the             : &length's shadow (slot 512 holds (As + 92) >> 3), length := 0 (slot 520), mode := COMMENT,
     slot 536 := s6, into COMMENT at         (Zg_infl_a_commentA.cmB_core).
   EXTRA's fall-through enters at         through nmB_core (ILOOPh). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_defsLA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_hbufA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_hdrJA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.BOBB.Zg_crc32_ifaceB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5B.GzCrcA.CrcB_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation asegs := RtImageB.rtb_psegs.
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
(* B twin (unit-d,           ;           s2(c)):                             (a copy of        's                 ) over                                                                         , md5                                  *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_tabA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_lvkitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_zriA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_hcrcA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Zg_infl_a_commentA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zn_gzh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Lib.ZBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.AI.Z_infl_a_copyA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.

(** RT-both's NAME (       ): the scan's entry (FNAME on: have spilled to slot 240 first, then the have test), its loop
    head, its join after the input byte's shadow check, and its end *)
Definition PC_NM_S : Z := 0xa3aa4.
Definition PC_NM_L : Z := 0xa3ae0.
Definition PC_NM_P : Z := 0xa3af8.
Definition PC_NM_X : Z := 0xa3c20.

(** NAME also spills to slot 16 (shad(check) around its header crc), so its recast covers 16 as well as 24 / 240 / 328 *)
Ltac frJ_recastN m1 :=
  repeat (lazymatch goal with FRM : rw_cells asegs m1 (ix_spb ?X) _ |- _ =>
            let F := fresh "FRMr" in
            (* [B14        ] the 1.4 B frame's junk slots: 16 stays, 24 is gone, 240 -> 232, 328 -> 320 *)
            (* [B14         p15] and 8: the header-crc path spills (As + 40) >> 3 + SHB to 8(s1) at 1.4 (      p15) *)
            first [ pose proof (Z_infl_a_copyA.rw_cells_C8_to_CB m1 _ _ 8%nat _ FRM eq_refl) as F
                  | pose proof (Z_infl_a_copyA.rw_cells_C8_to_CB m1 _ _ 16%nat _ FRM eq_refl) as F
                  | pose proof (Z_infl_a_copyA.rw_cells_C8_to_CB m1 _ _ 232%nat _ FRM eq_refl) as F
                  | pose proof (Z_infl_a_copyA.rw_cells_C8_to_CB m1 _ _ 320%nat _ FRM eq_refl) as F ];
            clear FRM; cbn [cell_upd csize Nat.eqb Nat.sub] in F; rename F into FRM end).

Ltac ma_close_imemJN RT AF m c :=
  lazymatch goal with |- IMEMJ ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEMJ_intro
    ltac:(idtac; frJ_recastN m1; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 8 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

Ltac lv_close_imemlN RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono asegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; frJ_recastN m1; lazymatch goal with FRM : rw_cells asegs m1 (ix_spb X) _ |- _ => do 9 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.

(** the both lineage's bk_ok across NAME's length := 0 and mode change (with or without the header crc's check) *)
Lemma bk_ok_lenB : forall s l m, bk_ok s -> bkmax (is_mode s) = 1050 -> bkmax m = 1050 -> bk_ok (iset_mode (iset_length s l) m).
Proof. intros s l m (H1 & H2) E1 E2. unfold bk_ok. cbn [is_back is_mode iset_mode iset_length]. rewrite E2. rewrite E1 in H2. lia. Qed.
Lemma bk_ok_lenckB : forall s v l m, bk_ok s -> bkmax (is_mode s) = 1050 -> bkmax m = 1050 -> bk_ok (iset_mode (iset_length (iset_check s v) l) m).
Proof. intros s v l m (H1 & H2) E1 E2. unfold bk_ok. cbn [is_back is_mode iset_mode iset_length iset_check]. rewrite E2. rewrite E1 in H2. lia. Qed.

Section B_NAME.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** NAME's zero scan (        ..        ): the same code as COMMENT's (cmB_loop), at NAME's PCs *)
Lemma nmB_loop : forall n X s c r Σ m q k l ms,
  ISTATB X m PC_NM_L q ms -> CMQB X r k q -> h11 q = wz (il_NI (ix_L X) + ir_next r + k) ->
  0 <= k -> Z.of_nat n = ir_have r - k -> (0 < n)%nat ->
  IMEMJ X (mkW s c r) m -> ART RT Σ m -> ix_ok X -> IΣ RT X Σ -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  is_head s = 0 ->
  let res := loopZ (Z.of_nat n) (Zn_gzh_kit.scan_step (ic_input c) (ir_next r) (ir_have r)) (k, l) in
  evt asegs (fun ms' => exists q', ISTATB X m PC_NM_X q' ms' /\ CMQB X r (fst res) q' /\ h22 q' = wz (snd res)) ms.
Proof.
  induction n as [|n IH]; intros X s c r Σ m [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] k l ms
    HL HQ E11 Hk Hn Hpos HMEM HA XO HS HREGS Pin Pin1 Phd res; [lia|]. subst res.
  rewrite Nat2Z.inj_succ in *. rewrite loopZ_step by lia.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  rewrite (Zn_gzh_kit.scan_step_k (ic_input c) (ir_next r) (ir_have r) k l) by lia.
  unfold ISTATB in HL. subst ms.
  unfold CMQB in HQ. hred_in HQ. destruct HQ as (E25 & E26 & E20 & E14 & E19 & E13 & E29 & E1 & E5 & E17 & E23).
  cbn [h11] in E11. subst. hred.
  pose proof HMEM as ((v512 & j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  assert (NXT : 0 <= ir_next r + k < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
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
  zs. br_true.
  zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y12 y15 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 y12 x13 x14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_NM_P) fc rv mm ro)) end).
  { intros y12 y15. unfold PC_NM_P. unfold iin in IN.
    zs. zs. zs. if_true.
    zs. zs.
    pose proof (u8ro_read asegs m _ _ (ir_next r + k) _ (wa (il_NI (ix_L X) + ir_next r + k)) IN (av8_nth _ _ _ NXT) ltac:(lia)
                  ltac:(unfold wa; f_equal; lia)) as RD.
    zs. clear RD.
    zs. rewrite ?Phd. if_true.
    zs. zs. zs. zs.
    rewrite <- Pin. set (v := arr_get (ic_input c) (ir_next r + k)) in *.
    assert (RV : 0 <= v < 256) by (subst v; exact (Rin (ir_next r + k))).
    rewrite (Zn_gzh_kit.bv8_lit v RV).
    br_cases K.
    - assert (V0 : v = 0) by (rewrite ?unsigned_lit in K by lia; lia).
      replace (negb (v =? 0) && (k + 1 <? ir_have r)) with false by (rewrite V0; reflexivity). cbv iota. cbn [fst snd].
      apply evt_done. eexists. split; [eapply ISTATB_intro; reflexivity|].
      split; [unfold CMQB; hred; repeat split; ireg| reflexivity].
    - assert (V1 : v <> 0) by (rewrite ?unsigned_lit in K by lia; lia).
      zs. zs. br_cases K2; rewrite ?unsigned_lit in K2 by lia.
      + replace (negb (v =? 0) && (k + 1 <? ir_have r)) with true
          by (symmetry; apply andb_true_intro; split; [apply negb_true_iff, Z.eqb_neq; exact V1| apply Z.ltb_lt; lia]).
        cbv iota. replace (Z.succ (Z.of_nat n) - 1) with (Z.of_nat n) by lia.
        eapply (IH X s c r Σ m (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (k + 1) v);
          [ eapply ISTATB_intro; reflexivity | unfold CMQB; hred; repeat split; ireg | hred; ireg
          | lia | lia | lia | exact HMEM | exact HA | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | exact Phd ].
      + replace (negb (v =? 0) && (k + 1 <? ir_have r)) with false
          by (symmetry; apply andb_false_intro2, Z.ltb_ge; lia).
        cbv iota. cbn [fst snd].
        zs. apply evt_done. eexists. split; [eapply ISTATB_intro; reflexivity|].
        split; [unfold CMQB; hred; repeat split; ireg| reflexivity]. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r + k) 7) with ((il_NI (ix_L X) + ir_next r + k) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.

Definition nm_resB (s : inflate_state) (c : icall) (r : iregs) (copy len : Z) : ares unit :=
  if negb (len =? 0) then ALeave (mkW (cm_s1 s c r copy) c (cm_r1 r copy))
  else arm_COMMENT (mkW (iset_mode (iset_length (cm_s1 s c r copy) 0) COMMENT) c (cm_r1 r copy)).

(**        : FNAME on and some input: have / bits spilled, the zero scan, the header crc, then COMMENT or the leave *)
Lemma nmB_scan : forall X s c r Σ q ms copy len,
  ILOOPh RT X (mkW s c r) Σ PC_NM_S q ms -> hhome X r q -> h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) ->
  h13 q = wz (Z.shiftr (il_As (ix_L X) + 28) 3 + SHB) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = NAME -> 0 < ir_have r ->
  scan_zero (ic_input c) (ir_next r) (ir_have r) = (copy, len) ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (nm_resB s c r copy len) ms' /\ LINV X (wof (nm_resB s c r copy len))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms copy len HL HH E29 E13 XO HS HREGS HP HM HHV ESZ.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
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
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h29 h13] in E29, E13.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_WB X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_WB X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_WB X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_WB_client RT X Σ XO HS)]. }
  unfold hc_WB in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  (* bnez a7 (       ): some input; bnez a0 (       ): UBSan's NULL test of next, a live input pointer *)
  assert (NH : negb (bv_eqb (wz (ir_have r)) (wz 0)) = true).
  { apply negb_true_iff. apply Bool.not_true_is_false. intros E. apply bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
    rewrite !unsigned_lit in E by lia. lia. }
  assert (NZ : negb (bv_eqb (wz (il_NI (ix_L X) + ir_next r)) (wz 0)) = true).
  { pose proof Rnh as Rnh0. rewrite Pin in Rnh0.
    apply negb_true_iff. apply Bool.not_true_is_false. intros E. apply bv_eqb_eq in E. apply (f_equal bv_unsigned) in E.
    rewrite !unsigned_lit in E by lia. lia. }
  zhide.
  unfold PC_NM_S.
  zs. zs. rewrite NH. cbv_concl_iota. clear NH.
  zs.
  zs. zs. rewrite NZ. cbv_concl_iota. clear NZ.
  zrun_to PC_NM_L.
  rewrite ?wz_notMB by lia.
  try (replace (Z.land (ir_have r) 4294967295) with (ir_have r) by (change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; reflexivity)).
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
    assert (HMc : IMEMJ X (mkW s c r) mc) by ma_close_imemJN RT AF m c;
    pose proof (AM mc MU WM) as HAc end.
  eapply evt_cut.
  { eapply (nmB_loop (Z.to_nat (ir_have r)) X s c r Σ _ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) 0 0);
      [ eapply ISTATB_intro; reflexivity
      | unfold CMQB; hred; repeat split; first [ ireg | rewrite
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.ZBridge.zb_lxor_ones by lia;
        reflexivity ]
      | hred; ireg
      | lia | lia | lia | exact HMc | exact HAc | exact XO0 | exact HS | exact HREGS0 | exact Pin | exact Pin1 | exact Phd ]. }
  cbv zeta. rewrite Z2Nat.id by lia. rewrite <- Zn_gzh_kit.scan_zero_eq, ESZ. cbn [fst snd].
  intros ms1 ([y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y19 y21 y22 y23 y24 y26 y28 y29 y30 y31 F1 fc1] & HL1 & HQ1 & E22').
  unfold ISTATB in HL1. subst ms1. unfold CMQB in HQ1. hred_in HQ1. cbn [h22] in E22'.
  destruct HQ1 as (Q23 & Q22 & Q21 & Q14 & Q19 & Q13 & Q29 & Q1 & Q5 & Q17 & Q24). subst.
  hred.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold apart in XOS, XIS. ix_sepS XO.
  unfold PC_NM_X.
  zs. zs. if_true.
  zs. rd_subA GA 28%nat 1%nat 1%nat. zs. clear RD.
  zs. rewrite (Zn_gzh_kit.byte1_eq (is_flags s) 1 2 512) by (reflexivity || lia).
  zs.
  assert (REGS1 : REGS c (cm_r1 r copy)).
  { clear - HREGS0 SRc HAV. destruct HREGS0 as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
    unfold cm_r1, REGS. ired. rewrite wrap32_id by lia.
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [split; assumption|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  assert (EH1 : ir_have (cm_r1 r copy) = ir_have r - copy) by (unfold cm_r1; ired; apply wrap32_id; lia).
  unfold nm_resB, cm_s1, hcrc_on. rewrite W4. cbn [Z.eqb negb andb].
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [H0|H1]; cbn [negb andb].
  - (* no header crc: UBSan's test and the byte test (       ) *)
    if_true.
    zs. br_true.
    zs. br_cases KL; rewrite ?unsigned_lit in KL by lia.
    + (* the last byte is 0: have -= copy, the tail (length := 0, mode := COMMENT, slot 536 := next + copy), COMMENT *)
      replace (negb (len =? 0)) with false by (rewrite KL; reflexivity). cbv iota.
      zrun_to PC_COMMENT.
      clear SEPNI SEPNO XOS XIS XSEP.
      eapply (cmB_core RT AF X (iset_mode (iset_length s 0) COMMENT) c (cm_r1 r copy) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
      * eapply ILOOPhJ_intro; ired; try reflexivity; [unfold cm_r1; ired; ma_close_imemJN RT AF m c| exact (AM _ MU WM)].
      * unfold hhome; hred; rewrite EH1; unfold cm_r1; ired; repeat split; ireg.
      * hred; reflexivity.
      * exact XO0.
      * exact HS.
      * exact REGS1.
      * split; [| apply bk_ok_lenB; [exact HBK| rewrite HM; reflexivity| reflexivity]].
        unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
      * reflexivity.
    + (* the last byte is not 0: the leave (       ) *)
      replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact KL). cbv iota.
      zrun_to PC_LEAVE.
      clear SEPNI SEPNO XOS XIS XSEP.
      apply evt_done. split.
      * cbn [IPOSTJ]. eapply ILEAVE_intro; ired; rewrite ?EH1; unfold cm_r1; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        lv_close_imemlN RT AF m c.
      * cbn [wof]. unfold hide in Pisr. right; right. split; [| exact HBK].
        eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity
          | left; rewrite HM; unfold NAME, FLAGS, HCRC; lia
          | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
  - (* the header crc (wrap & 4 on at PATGz) *)
    if_false.
    zs. zs. zs. zs. zs. if_true.
    rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD.
    zs. rewrite ?zx8_litB by lia. rewrite ?(Z.mod_small (is_wrap s) (2^8)) by lia. rewrite ?W4. zs.
    if_false.
    zrun_to 0x96d40.
    pose proof Rnh as Rnh'. rewrite Pin in Rnh'.
    assert (LSL : Z.of_nat (length (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) copy))) = copy).
    { rewrite length_map. unfold arr_slice. rewrite arr_slice_nat_length. lia. }
    destruct (xo_nich _ XO) as (pi & ki & INp & Hp1 & Hp2 & _).
    eapply evt_cut.
    { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      lazymatch type of MU with munch ?W _ _ =>
        pose proof (proj2 (af_acc_live RT AF Σ mc pi ki (AM mc MU WM) ltac:(rewrite LV; exact INp))) as ACC;
        pose proof (acc_sub asegs mc pi ki (il_NI (ix_L X) + ir_next r) copy ACC ltac:(lia) ltac:(lia)) as ACCi; clear ACC;
        pose proof IN as INc; unfold iin in INc;
        apply (u8ro_transport asegs W m mc) in INc; [| exact MU | rewrite av8_length, Z2Nat.id by lia; cbn [disjoint_from]; lia ];
        fold (iin mc X) in INc
      end end.
      pose proof (iin_slice_bytesB _ X (ir_next r) copy INc ltac:(lia) ltac:(lia) ltac:(lia)) as BY.
      lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
        apply (CrcB_wrap.crc32_specB_iface RT AF Σ (ix_lo X) (is_check s) (il_NI (ix_L X) + ir_next r) (map (Z_to_bv 8) (arr_slice (ix_input X) (ir_next r) copy)));
        [ assumption
        | exact (af_client_consts RT AF Σ mc (AM mc MU WM))
        | exact (AM mc MU WM)
        | rewrite SP0; lia
        | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
        | rewrite EUB; unfold Zg_crc32_ifaceB.ZB_CRC32_STACK; lia
        | rewrite EUB; unfold USTACK_TOP; lia
        | lia | lia | rewrite LSL; lia | rewrite LSL; lia | left; rewrite LSL; lia
        | exact BY | rewrite LSL; exact ACCi
        | reflexivity | reflexivity | rewrite LSL; reflexivity ] end. }
    cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m3 & -> & MUa & WMa & MI1 & STK1).
    rewrite EUB in MUa, STK1.
    rewrite (ret_pc_even 0xa3c90) by lia.
    lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m3 MUa WMa end. clear MUa WMa.
    rewrite (map_unsigned_bytesB (arr_slice (ix_input X) (ir_next r) copy)).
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
    zrun_to 0xa3cb0.
    zs. br_true.
    zs. br_cases KL; rewrite ?unsigned_lit in KL by lia.
    + replace (negb (len =? 0)) with false by (rewrite KL; reflexivity). cbv iota.
      zrun_to PC_COMMENT.
      clear SEPNI SEPNO XOS XIS XSEP.
      eapply (cmB_core RT AF X _ c (cm_r1 r copy) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
      * eapply ILOOPhJ_intro; ired; try reflexivity; [unfold cm_r1; ired; ma_close_imemJN RT AF m c| exact (AM _ MU WM)].
      * unfold hhome; hred; rewrite EH1; unfold cm_r1; ired; repeat split; ireg.
      * hred; reflexivity.
      * exact XO0.
      * exact HS.
      * exact REGS1.
      * split; [| apply bk_ok_lenckB; [exact HBK| rewrite HM; reflexivity| reflexivity]].
        unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
          | right; right; exact GZ| exact CKR| reflexivity..| exact Pisr].
      * reflexivity.
    + replace (negb (len =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact KL). cbv iota.
      zrun_to PC_LEAVE.
      clear SEPNI SEPNO XOS XIS XSEP.
      apply evt_done. split.
      * cbn [IPOSTJ]. eapply ILEAVE_intro; ired; rewrite ?EH1; unfold cm_r1; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        lv_close_imemlN RT AF m c.
      * cbn [wof]. unfold hide in Pisr. right; right. split; [| apply bk_ok_checkB; exact HBK].
        eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity
          | left; ired; rewrite HM; unfold NAME, FLAGS, HCRC; lia
          | right; right; exact GZ| exact CKR| reflexivity..| exact Pisr].
Qed.

(** NAME's entry         (B), at B's IMEM (slots 536 and 512 exact): FNAME off -> the tail and COMMENT; on with no
    input -> the leave; on -> the scan *)
Lemma nmB_core : forall X s c r Σ q ms,
  ILOOPh RT X (mkW s c r) Σ PC_NAME q ms -> hhome X r q -> h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = NAME ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_NAME (mkW s c r)) ms' /\ LINV X (wof (arm_NAME (mkW s c r)))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HH E29 XO HS HREGS HP HM.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  pose proof GZ as (GZ1 & GZ2 & GZ3).
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  pose proof HL as HL0.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. pose proof HH as HH0. hred_in HH. cbn [h29] in E29.
  destruct HH as (E1 & E15 & E5 & E17 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_WB X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_WB X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_WB X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_WB_client RT X Σ XO HS)]. }
  unfold hc_WB in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold apart in XOS, XIS. ix_sepS XO.
  zhide.
  unfold PC_NAME.
  zs. zs. zs. zs. zs. if_true.
  rd_subA GA 28%nat 1%nat 1%nat. zs. clear RD.
  zs. rewrite (Zn_gzh_kit.byte1_eq (is_flags s) 3 8 2048) by (reflexivity || lia).
  zs.
  destruct (Z.eqb_spec (Z.land (is_flags s) 2048) 0) as [F0|F1].
  - (* FNAME off: head's shadow, head NULL, s6 := next (       ), the tail, COMMENT *)
    rewrite (arm_NAME_skip_run s c r F0). if_false.
    zrun_to 0xa3a6c. zs. rewrite ?Phd. if_true.
    zrun_to PC_COMMENT.
    clear SEPNI SEPNO XOS XIS XSEP.
    eapply (cmB_core RT AF X (iset_mode (iset_length s 0) COMMENT) c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPhJ_intro; ired; try reflexivity; [ma_close_imemJN RT AF m c| exact (AM _ MU WM)].
    + unfold hhome; hred; repeat split; ireg.
    + hred; reflexivity.
    + exact XO0.
    + exact HS.
    + exact HREGS0.
    + split; [| apply bk_ok_lenB; [exact HBK| rewrite HM; reflexivity| reflexivity]].
      unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold COMMENT, FLAGS, HCRC; cbn; lia
        | right; right; exact GZ| exact P6| reflexivity..| exact Pisr].
    + reflexivity.
  - (* FNAME on *)
    if_true.
    destruct (Z.eqb_spec (ir_have r) 0) as [KH0|KH].
    + (* no input: have spilled (slot 240), bnez a7 falls to the leave (       ) *)
      rewrite (arm_NAME_dry_run s c r F1 KH0).
      assert (NH : negb (bv_eqb (wz (ir_have r)) (wz 0)) = false) by (rewrite KH0; reflexivity).
      zs. zs. rewrite NH. cbv_concl_iota. clear NH.
      zrun_to PC_LEAVE.
      clear SEPNI SEPNO XOS XIS XSEP.
      apply evt_done. split; [| cbn [wof]; right; right; exact HP].
      cbn [IPOSTJ]. eapply ILEAVE_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      lv_close_imemlN RT AF m c.
    + (* some input: the scan, from         *)
      destruct (scan_zero (ic_input c) (ir_next r) (ir_have r)) as [copy len] eqn:ESZ.
      rewrite (arm_NAME_scan_run s c r copy len F1 KH ESZ). fold (nm_resB s c r copy len).
      clear SEPNI SEPNO XOS XIS XSEP.
      eapply (nmB_scan X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) _ copy len);
        [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold hhome; hred; repeat split; reflexivity
        | hred; reflexivity | hred; ireg
        | exact XO0 | exact HS | exact HREGS0 | exact HP | exact HM | lia | exact ESZ ].
Qed.

(** NAME's arm at B (A's name, the n = 0 names rule) *)
Lemma arm_NAME_okzA : forall flush, arm_stmtzA RT flush NAME PC_NAME arm_NAME.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_NAME _ _ _ _ _ ms HL) as (q & HQ & E10 & E11 & E12 & E26 & E29 & HH).
  exact (nmB_core X s c r Σ q ms HQ HH E29 XO HS HREGS HP HM).
Qed.

End B_NAME.
