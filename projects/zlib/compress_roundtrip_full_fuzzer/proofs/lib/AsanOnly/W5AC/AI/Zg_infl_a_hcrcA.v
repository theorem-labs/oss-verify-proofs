(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6a]                          NEW. inflate's HCRC arm on the RT ASan image (rt131), at PATGz: the A twin of plain
   W5N/P/Zn_infl_a_hcrc, at the J-level states of Zg_infl_hdrJA (the frame slot spb + 504 may be dirty: COMMENT's
   header crc writes it before it falls into HCRC; see                     ). The statement is arm_stmtzA
   (       's r9b Zg_infl_defsLA           post IPOSTJ; ILEAVE quantifies v504).
   -        : flags' shadow and lwu; FHCRC off (flags & 0x200 = 0): s11 := &strm->adler, to the tail (hcrcA_skip);
   -        ..       : NEEDBITS 16 (LENGTH's loop shape,
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_lengthA.lengthA_loop; the leave
     is        ) with
     s11 = &strm->adler and ra = head's shadow index carried (HCQ);
   -         (hcrcA_check): wrap's shadow and byte, wrap & 4 (on at PATGz), check's shadow and lhu, hold against the
     check's low 16 bits: BAD header crc mismatch (       : strm->msg        , frame next,         mode BAD) or
     INITBITS (       ) and the tail;
   -         (hcrcA_tail): frame next, head's shadow, head NULL, crc32(0, Z_NULL, 0) (CrcA_wrap.crc32_null_specA),
     check := 0 and strm->adler := 0 with their shadows, mode := TYPE, the dispatch.
   COMMENT's fall-through enters at         through hcrcA_core (ILOOPkJ5). *)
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
Local Ltac sp_on := idtac.
Local Ltac sp_lib :=
        first [ OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.LiaTuning.zify_prune;
                  first [
                    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.LiaTuning.zify_noeuclid;
                    Z.euclidean_division_equations_cleanup; xlia Lia.zchecker
                        | Zify.zify; xlia Lia.zchecker ]
                | Zify.zify; xlia Lia.zchecker ].
Local Ltac Lia.lia ::=
  first [ solve [ sp_on; sp_c1; sp_lib ]
        | solve [ sp_on; sp_c2; sp_lib ]
        | sp_lib ].
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.tlia ::=
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_clear_big;
  first [ solve [ sp_on; sp_c1; Zify.zify; xlia Lia.zchecker ]
        | solve [ sp_on; sp_c2; Zify.zify; xlia Lia.zchecker ]
        | Zify.zify; xlia Lia.zchecker
        | OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.StoreFast.sf_unhide;
          first [ solve [ sp_on; sp_c1; Zify.zify; xlia Lia.zchecker ]
                | solve [ sp_on; sp_c2; Zify.zify; xlia Lia.zchecker ]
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
        | solve [ sp_on; sp_sep ]
        | lia
        | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].
Section A_HCRC.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Definition PC_HC_L : Z := (symaddr (Symbols.Asan.s_inflate + 0x2b8c)%Z).
Definition PC_HC_P : Z := (symaddr (Symbols.Asan.s_inflate + 0x2ba8)%Z).
Definition PC_HC_J : Z := (symaddr (Symbols.Asan.s_inflate + 0x2be8)%Z).
Definition PC_HC_T : Z := (symaddr (Symbols.Asan.s_inflate + 0x2c34)%Z).

(* [G1                   ] HCQ and hcrcA_loop / nbh / skip / core drop 1.3.1's `h22 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)` (ra; 1.4 keeps head >> 3 only in frame slot 504, fixed by Zg_infl_hdrJ5A's IMEMKJ5). *)
Definition HCQ (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h23 q = wz (il_S (ix_L X) + 96) /\ h26 q = wz (il_NI (ix_L X) + ir_next r1)
  /\ hhome X r1 q.

Lemma hcrcA_loop : forall f X s c r Σ q ms,
  ILOOPkJ5 RT X (mkW s c r) Σ PC_HC_L q ms -> hhome X r q ->
  h11 q = wz (il_NI (ix_L X) + ir_next r) -> h14 q = wz (il_NI (ix_L X) + ir_next r) -> h15 q = wz (ir_bits r) ->
  h23 q = wz (il_S (ix_L X) + 96) -> h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGkJ5 RT X Σ s c (NEEDBITS_k f 16 (mkW s c r)) PC_HC_J (HCQ X)) ms.
Proof.
  induction f as [|f IH]; intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E11 E14 E15 E23 E26 XO HS HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h11 h14 h15 h26 h23] in E11, E14, E15, E23, E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & v488 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_HC_L.
  zs. br_cases K.
  2:{
      rewrite (Zg_infl_defs.NB_dry f 16 s c r) by lia.
      zs. zs. zs. zs. zs. zs. if_true.
      apply evt_done. right. exists r. split; [reflexivity|].
      eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMKJ5; [exact HMEM| reflexivity..]| exact HA]. }
  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E22 & E2 & E5 & E6 & E3 & E4 & E1 & E8 & E9 & RH1).
  apply (id : _ -> hide _) in RH.
  destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read asegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zs. zs. zs. zs. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (REST : forall y15 y16 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_HC_P) fc rv mm ro)) end).
  { intros y15 y16. unfold PC_HC_P. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. zs. clear RD. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPkJ5_intro; try reflexivity; [eapply IMEMKJ5_regs; [exact HMEM| symmetry; assumption..]| exact HA]
                 | unfold hhome; hred; rewrite E2, E5, E6, E4; repeat split; ireg
                 | hred; rewrite E22; ireg | hred; rewrite E22; ireg | hred; rewrite E6; ireg | hred; reflexivity | hred; rewrite E22; ireg
                 | exact XO | exact HS | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 16 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPkJ5_intro; try reflexivity; [eapply IMEMKJ5_regs; [exact HMEM| symmetry; assumption..]| exact HA].
      -- unfold HCQ, hhome. hred. rewrite E22, E2, E5, E6, E4. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.
Lemma hcrcA_nbh : forall X s c r Σ q ms,
  ILOOPkJ5 RT X (mkW s c r) Σ PC_HCRC q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> Zg_infl_defs.GZF (is_flags s) -> Z.land (is_flags s) 512 <> 0 ->
  evt asegs (NBGkJ5 RT X Σ s c (NEEDBITS 16 (mkW s c r)) PC_HC_J (HCQ X)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP GZF F1.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & v488 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & P5 & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input] in P5, Pin, Pin1.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  zhide.
  unfold PC_HCRC.
  zs. zs. zs. zs.
  if_true. zs. zs. zs.
  assert (GZ : 0 < is_flags s < 65536) by exact (proj1 GZF).
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  rewrite EZ. br_true.
  zs. zs. br_cases K.
  -
    rewrite (Zg_infl_defs.NB_top), (Zg_infl_defs.NB_done 8 16 s c r) by lia.
    zs. apply evt_done. left. eexists r, _. split; [reflexivity| split].
    + eapply ILOOPkJ5_intro; try reflexivity; [exact HMEM| exact HA].
    + unfold HCQ, hhome. hred. repeat split; reflexivity.
  -
    zs. zs. zs. zs.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (hcrcA_loop 8%nat X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPkJ5_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
      | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.
Definition hc_W (X : ictx) : list ivl :=
  [(ix_lo X, ix_spb X + 536); (il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + 168)].
Lemma hc_W_client : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (hc_W X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs. destruct (xo_sf _ XO) as (INf & F1 & F2). unfold hc_W.
  apply wclient_cons; [intros x Hx; left; unfold USTACK_TOP; lia|].
  apply wclient_cons; [intros x Hx; right; right; right; left; exists (ix_sf X), (ix_sk X); rewrite FRS; unfold ix_frames; split; [right; exact INf| lia]|].
  apply wclient_cons; [| apply wclient_nil]. intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. rewrite LV. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
Qed.
Lemma hcrcA_tail : forall X s c r Σ q ms,
  ILOOPkJ5 RT X (mkW s c r) Σ PC_HC_T q ms -> HCQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC -> Zg_infl_defs.GZF (is_flags s) ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (hc_ok s c r) ms' /\ LINV X (wof (hc_ok s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM GZ.
  destruct HL as (m & -> & HMEM & HA).
  unfold HCQ, hhome in HQ. hred_in HQ. destruct HQ as (E23 & E26 & E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & v488 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *. clear HMEM.
  pose proof HP as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear Rin PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_W_client X Σ XO HS)]. }
  unfold hc_W in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  unfold hc_ok.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  zhide.
  unfold PC_HC_T.
  zs. zs. zs. zs. if_true. zs. zs. zs.
  rewrite Phd. if_true.
  zs. zs. zs. zs.
  eapply evt_cut.
  { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
      apply (CrcA_wrap.crc32_null_specA RT AF Σ (ix_lo X));
      [ assumption
      | exact (AM mc MU WM)
      | rewrite SP0; lia
      | rewrite EUB; first [exact STK| eapply stk_wmono'; [exact STK| exact WM]]
      | rewrite EUB; unfold CrcA_kit.ZA_CRC32_STACK; lia
      | rewrite EUB; unfold USTACK_TOP; lia
      | reflexivity ] end. }
  cbv beta. intros ms1 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & MUa & WMa & MI1 & STK1).
  rewrite EUB in MUa, STK1.
  rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflate + 0x2ca8)%Z)) by lia.
  lazymatch type of MUa with munch _ ?mc _ => transport_after_call_fast asegs mc m1 MUa WMa end. clear MUa WMa.
  zs.
  zs. zs. zs. zs. if_true. zs. zs.
  zs. zs. zs. zs. zs. zs. zs. zs. zs. if_true. zs. zs.
  (* [G1        ] 1.4:         sd check,         lb (mode's shadow),                        bnez (not taken), then
            ..        the mode store and j the dispatch *)
  zs. zs. zs. zs. if_false. zs. zs. zs. zs.
  unfold icrc32_init.
  clear SEPNI SEPNO XOS XIS XSEP.
  apply evt_done. split.
  + cbn [IPOSTJ]. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    ma_close_imemJ RT AF m c.
  + cbn [wof]. unfold hide in Pisr. left. eapply Zg_infl_defs.PATG_of_PATGz; [exact HP| reflexivity| reflexivity| reflexivity
      | right; split; [exact GZ| cbn; lia]| unfold TYPE, FLAGS, HCRC; cbn; lia| reflexivity..|]. exact Pisr.
Qed.
Lemma zx8_litA : forall z, 0 <= z < 2^64 -> bv_unsigned (zx8 (Z_to_bv 64 z)) = z mod 2^8.
Proof.
  intros z Hz. unfold zx8. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^8) ltac:(lia)). apply unsigned_lit. lia.
Qed.
Lemma zx16_litA : forall z, 0 <= z < 2^64 -> bv_unsigned (zx16 (Z_to_bv 64 z)) = z mod 2^16.
Proof.
  intros z Hz. unfold zx16. rewrite (unsigned_lit z) by lia.
  pose proof (Z.mod_pos_bound z (2^16) ltac:(lia)). apply unsigned_lit. lia.
Qed.

Definition hc_resA (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  if negb (Z.land (is_wrap s) 4 =? 0) && negb (ir_hold r1 =? Z.land (is_check s) 65535)
  then ARun tt (mkW (iset_mode s BAD) (icset_msg c MSG_header_crc_mismatch) r1)
  else hc_ok s c (irset_bits (irset_hold r1 0) 0).

Lemma arm_HCRC_resA : forall s c r r1, Z.land (is_flags s) 512 <> 0 -> NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) ->
  arm_HCRC (mkW s c r) = hc_resA s c r1.
Proof.
  intros s c r r1 Hf HN. unfold hc_resA.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 4) 0) as [W|W]; [cbn [negb andb]; apply arm_HCRC_ok_run; [exact Hf| exact HN| left; exact W]|].
  destruct (Z.eqb_spec (ir_hold r1) (Z.land (is_check s) 65535)) as [K|K]; cbn [negb andb].
  - apply arm_HCRC_ok_run; [exact Hf| exact HN| right; exact K].
  - apply arm_HCRC_bad; assumption.
Qed.

Lemma hcrcA_check : forall X s c r Σ q ms,
  ILOOPkJ5 RT X (mkW s c r) Σ PC_HC_J q ms -> HCQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC -> Zg_infl_defs.GZF (is_flags s) ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (hc_resA s c r) ms' /\ LINV X (wof (hc_resA s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP HM GZ.
  pose proof HL as HL0. pose proof HQ as HQ0. pose proof XO as XO0.
  destruct HL as (m & -> & HMEM & HA).
  unfold HCQ, hhome in HQ. hred_in HQ. destruct HQ as (E23 & E26 & E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & v488 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  assert (ET2 : is_check s mod 2 ^ 16 = Z.land (is_check s) 65535).
  { change 65535 with (Z.ones 16). rewrite Z.land_ones by lia. reflexivity. }
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear Rin PHW PFB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_WfS X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (ix_WfS X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_WfS X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_WfS RT X Σ XO HS)]. }
  unfold ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
  unfold hc_resA. rewrite W4. change (negb (4 =? 0)) with true. cbn [andb].
  zhide.
  unfold PC_HC_J.
  zs. zs. zs. zs. zs. if_true.
  rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD.
  zs. Local Ltac sp_on ::= fail. rewrite ?zx8_litA by lia. Local Ltac sp_on ::= idtac. Local Ltac sp_on ::= fail. rewrite ?(Z.mod_small (is_wrap s) (2^8)) by lia. Local Ltac sp_on ::= idtac. rewrite ?W4. zs.
  if_false. zs. zs. zs. zs. zs. if_true.
  rd_subA GA 40%nat 0%nat 2%nat. zs. clear RD.
  zs. br_cases K; rewrite ?zx16_litA in K by lia.
  -
    replace (ir_hold r =? Z.land (is_check s) 65535) with false by (symmetry; apply Z.eqb_neq; rewrite <- ET2; exact K).
    cbn [negb andb].
    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs.
    Local Ltac sp_on ::= fail. zs. Local Ltac sp_on ::= idtac. zs. if_true.
    zs. zs. zs.
    clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. split.
    + cbn [IPOSTJ]. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      ma_close_imemJ RT AF m c.
    + cbn [wof]. unfold hide in Pisr. right; right.
      eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity
        | right; left; reflexivity| exact P6| reflexivity..| exact Pisr].
  -
    replace (ir_hold r =? Z.land (is_check s) 65535) with true by (symmetry; apply Z.eqb_eq; rewrite <- ET2; exact K).
    cbn [negb andb].
    assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
    { clear - HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo).
      unfold REGS, HB. ired. change (2 ^ 0) with 1.
      split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
      split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
    zs. zs.
    eapply (hcrcA_tail X s c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
    + eapply ILOOPkJ5_intro; try reflexivity; [eapply IMEMKJ5_regs; [exact HMEM| reflexivity..]| exact HA].
    + unfold HCQ, hhome. hred. repeat split; reflexivity.
    + exact XO0.
    + exact HS.
    + exact REGS0.
    + eapply Zg_infl_defs.PATGz_regs; [exact HP| reflexivity| reflexivity| reflexivity| intros E; rewrite HM in E; discriminate E].
    + exact HM.
    + exact GZ.
Qed.
Lemma hcrcA_skip : forall X s c r Σ q ms,
  ILOOPkJ5 RT X (mkW s c r) Σ PC_HCRC q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC -> Zg_infl_defs.GZF (is_flags s) ->
  Z.land (is_flags s) 512 = 0 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (hc_ok s c r) ms' /\ LINV X (wof (hc_ok s c r))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP HM GZ F0.
  pose proof XO as XO0. pose proof GZ as (GZ1 & _).
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & v488 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  assert (EZ : bv_unsigned (zx32 (wz (is_flags s))) = is_flags s).
  { unfold zx32. rewrite (unsigned_lit (is_flags s)) by lia. rewrite Z.mod_small by lia. apply unsigned_lit. lia. }
  zhide.
  unfold PC_HCRC.
  zs. zs. zs. zs. if_true. zs. zs. zs.
  rewrite ?EZ. rewrite F0. if_false.
  zs. zs.
  eapply (hcrcA_tail X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPkJ5_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold HCQ, hhome; hred; repeat split; reflexivity
    | exact XO0 | exact HS | exact HREGS | exact HP | exact HM | exact GZ ].
Qed.
Lemma hcrcA_core : forall X s c r Σ q ms,
  ILOOPkJ5 RT X (mkW s c r) Σ PC_HCRC q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = HCRC ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_HCRC (mkW s c r)) ms' /\ LINV X (wof (arm_HCRC (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH E26 XO HS HREGS HP HM.
  pose proof HP as (_ & _ & _ & _ & P5 & _). cbn [w_s w_c w_r] in P5.
  assert (GZ : Zg_infl_defs.GZF (is_flags s)) by (destruct P5 as [E|[E|E]]; [rewrite HM in E; discriminate E| rewrite HM in E; discriminate E| exact E]).
  destruct (Z.eqb_spec (Z.land (is_flags s) 512) 0) as [F0|F1].
  - rewrite (arm_HCRC_skip_run s c r F0). exact (hcrcA_skip X s c r Σ q ms HL HH E26 XO HS HREGS HP HM GZ F0).
  - eapply evt_cut; [exact (hcrcA_nbh X s c r Σ q ms HL HH E26 XO HS HREGS HP GZ F1)|].
    intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
    2:{ rewrite (arm_HCRC_leave s c r _ F1 EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
        destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
        eapply Zg_infl_defs.PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
    rewrite (arm_HCRC_resA s c r r1 F1 EN).
    destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
    assert (HP1 : PATGz X (mkW s c r1)) by (eapply Zg_infl_defs.PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]).
    exact (hcrcA_check X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 HM GZ).
Qed.

Lemma arm_HCRC_okzA : forall flush, arm_stmtzA RT flush HCRC PC_HCRC arm_HCRC.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_HCRC _ _ _ _ ms HL) as (q & HQ & _ & _ & _ & E26 & HH).
  exact (hcrcA_core X s c r Σ q ms (ILOOPkJ5_of_ILOOPh RT _ _ _ _ _ _ HQ) HH E26 XO HS HREGS HP HM).
Qed.
End A_HCRC.
