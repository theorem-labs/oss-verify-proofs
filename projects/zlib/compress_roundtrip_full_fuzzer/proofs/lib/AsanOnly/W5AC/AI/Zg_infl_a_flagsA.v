(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [A14] g-residue            DEV transplant (               ) of the d12 stage copy onto the 1.4 inflate keystone: pcs by the linked 1.3.1 -> 1.4 maps, the home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* For each allocator (W5AC/ZAllocator.v). *)
(* [N6]                          NEW. inflate's FLAGS arm on the RT ASan image (the A twin of                      ),
   at the r9b statement
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_defsLA.arm_stmtzA (post IPOSTJ):
   -        : bits > 15 cannot happen (PATGz: FLAGS has 0 or 8 bits); the NEEDBITS 16 loop (       , flA_loop:
     OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_osA.osA_loop at FLAGS's PCs),
       so it ends at exactly 16 bits and hold < 2^16;
   -         (flA_ck): flags := hold; the method byte not 8, or a reserved flag, is BAD with its msg (mode := BAD at
            , to the loop head        , IHEAD); else (       ) state->head is NULL and, with the header crc on
     (hold & 512, wrap & 4), CRC2 of the hold into the fake frame's hbuf and crc32 over it
     (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_exlenA.hk_close at the join);
   -         (flA_fin): INITBITS, mode := TIME, into TIME's loop entry         (tmA_on0 = tmA_lp0 + timeA's tail). *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_nameA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_extraA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_exlenA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_osA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanOnly.W5AC.AI.Zg_infl_a_timeA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanOnly.W5A.GzCrcA.CrcA_wrap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zn_gzh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.FillWinModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Asan.ZL2W.RtImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkStore.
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
(** Z.SymEx2Expr.land_upper, local *)
Lemma land_upperA : forall a b, 0 <= a -> 0 <= Z.land a b <= a.
Proof.
  intros a b Ha.
  assert (H0 : 0 <= Z.land a b) by (apply Z.land_nonneg; left; exact Ha).
  split; [exact H0|].
  assert (E : a = Z.lor (Z.land a b) (Z.ldiff a b)).
  { apply Z.bits_inj'. intros i Hi.
    rewrite Z.lor_spec, Z.land_spec, Z.ldiff_spec.
    destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  assert (Hd : 0 <= Z.ldiff a b) by (apply Z.ldiff_nonneg; left; exact Ha).
  assert (Hdis : Z.land (Z.land a b) (Z.ldiff a b) = 0).
  { apply Z.bits_inj'. intros i Hi.
    rewrite Z.land_spec, Z.land_spec, Z.ldiff_spec, Z.bits_0.
    destruct (Z.testbit a i), (Z.testbit b i); reflexivity. }
  pose proof (Z.add_nocarry_lxor _ _ Hdis) as Hx.
  rewrite Z.lxor_lor in Hx by exact Hdis.
  lia.
Qed.

(** past NEEDBITS 16 (exactly 16 bits): W5N Zn_infl_a_flags.fl_res / arm_FLAGS_res, local *)
Definition fl_resA (s : inflate_state) (c : icall) (r1 : iregs) : ares unit :=
  if negb (Z.land (swrap32 (ir_hold r1)) 255 =? Z_DEFLATED)
  then ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_compression_method) r1)
  else if negb (Z.land (swrap32 (ir_hold r1)) 57344 =? 0)
  then ARun tt (mkW (iset_mode (fl_s1 s (ir_hold r1)) BAD) (icset_msg c MSG_unknown_header_flags_set) r1)
  else arm_TIME (mkW (iset_mode (fl_s2 s (ir_hold r1)) TIME) c (irset_bits (irset_hold r1 0) 0)).

Lemma arm_FLAGS_resA : forall s c r r1, NEEDBITS 16 (mkW s c r) = ARun tt (mkW s c r1) -> arm_FLAGS (mkW s c r) = fl_resA s c r1.
Proof.
  intros s c r r1 HN. unfold fl_resA.
  destruct (Z.eqb_spec (Z.land (swrap32 (ir_hold r1)) 255) Z_DEFLATED) as [M|M]; cbn [negb].
  - destruct (Z.eqb_spec (Z.land (swrap32 (ir_hold r1)) 57344) 0) as [F|F]; cbn [negb].
    + apply arm_FLAGS_run; assumption.
    + apply arm_FLAGS_bad2; assumption.
  - apply arm_FLAGS_bad1; assumption.
Qed.
Section A_FLAGS.
Context {ALLOC : allocator}.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* [G1                   ] every flagsA lemma drops 1.3.1's `h22 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)` (ra; 1.4 keeps head >> 3 only in frame slot 504, fixed by ILOOPk's IMEMK). *)
Definition PC_FL_L : Z := (symaddr (Symbols.Asan.s_inflate + 0x7c8)%Z).
Definition PC_FL_P : Z := (symaddr (Symbols.Asan.s_inflate + 0x7e4)%Z).
Definition PC_FL_T : Z := (symaddr (Symbols.Asan.s_inflate + 0xdcc)%Z).

(** FLAGS's NEEDBITS 16 loop (       ):
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_osA.osA_loop at FLAGS's PCs (addw
  s3 for add s3), exit         *)
Lemma flA_loop : forall f X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_FL_L q ms -> hhome X r q ->
  h11 q = wz (il_NI (ix_L X) + ir_next r) -> h13 q = wz (il_NI (ix_L X) + ir_next r) -> h14 q = wz (ir_bits r) ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> ic_input c = ix_input X -> arr_len (ix_input X) < 2^31 ->
  ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS_k f 16 (mkW s c r)) PC_FL_T (OSQ X)) ms.
Proof.
  induction f as [|f IH]; intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E11 E13 E14 E26 XO HS HREGS Pin Pin1 HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h11 h13 h14 h26] in E11, E13, E14, E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_FL_L.
  zs. br_cases K.
  2:{
      rewrite (Zg_infl_defs.NB_dry f 16 s c r) by lia.
      zs. zs. zs. zs. zs. zs. if_true.
      apply evt_done. right. exists r. split; [reflexivity|].
      eapply ILEAVE_intro; ired; [ireg .. | eapply IMEML_of_IMEMK; [exact HMEM| reflexivity..]| exact HA]. }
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
      assert (REST : forall y14 y15 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 y14 y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_FL_P) fc rv mm ro)) end).
  { intros y14 y15. unfold PC_FL_P. unfold iin in IN.
    pose proof (u8ro_read asegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) IN (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD.
    zs. zs. clear RD. zs. zs. zs. zs. zs. zs. zs. zs. rewrite <- Pin. rewrite !pull_shift by lia.
    zs. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia.
      eapply IH; [ eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA]
                 | unfold hhome; hred; rewrite E2, E5, E6, E4; repeat split; ireg
                 | hred; rewrite E22; ireg | hred; rewrite E22; ireg | hred; rewrite E6; ireg | hred; rewrite E22; ireg
                 | exact XO | exact HS | exact HREGS1 | exact Pin | exact Pin1 | rewrite E6; lia | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 16 s c (pullr c r)) by (rewrite E6; lia).
      zs. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|]. split.
      -- eapply ILOOPk_intro; try reflexivity; [eapply IMEMK_regs; [exact HMEM| symmetry; assumption..]| exact HA].
      -- unfold OSQ, hhome. hred. rewrite E22, E2, E5, E6, E4. repeat split; ireg. }
  zs. destruct SHOK as [G0 | (G1 & G2)].
  + rewrite G0. if_false. apply REST.
  + ifT. zs. zs.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply REST.
Qed.
(** TIME from its loop's entry         with bits < 32 (FLAGS's tail): three moves into
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanOnly.W5AC.AI.Zg_infl_a_timeA.tmA_loop *)
Lemma tmA_lp0 : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_TM_P0 q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> ir_bits r < 32 ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS 32 (mkW s c r)) PC_TM_T (OSQ X)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP HB.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input] in Pin, Pin1.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  unfold PC_TM_P0.
  zs. zs. zs.
  rewrite Zg_infl_defs.NB_top.
  eapply (tmA_loop RT AF 8%nat X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
    [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
    | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
    | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

(** TIME from         with bits < 32: tmA_lp0, then tmA_core's tail *)
Lemma tmA_on0 : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_TM_P0 q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = TIME -> 0 <= is_length s < 2^32 -> ir_bits r < 32 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_TIME (mkW s c r)) ms' /\ LINV X (wof (arm_TIME (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH E26 XO HS HREGS HP HM HLEN HB.
  eapply evt_cut; [exact (tmA_lp0 X s c r Σ q ms HL HH E26 XO HS HREGS HP HB)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_TIME_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (Zg_infl_defs.NBG_leave_facts c 32 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _).
      eapply Zg_infl_defs.PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]. }
  rewrite (arm_TIME_run s c r r1 EN).
  destruct (Zg_infl_defs.NBG_run_facts c 32 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB32 & _).
  assert (HP1 : PATGz X (mkW s c r1)) by (eapply Zg_infl_defs.PATGz_pulled; [exact HP| exact HPL| intros E; rewrite HM in E; discriminate E]).
  exact (tmA_tail RT AF X s c r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP1 HM HLEN).
Qed.

Definition PC_FL_F : Z := (symaddr (Symbols.Asan.s_inflate + 0x215c)%Z).

(** FLAGS's join         (both crc paths): INITBITS, mode := TIME (       ), into TIME's loop entry         *)
Lemma flA_fin : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_FL_F q ms -> TMF X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0)) -> 0 <= is_length s < 2^32 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_TIME (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_TIME (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP0 HLEN.
  pose proof XO as XO0.
  pose proof HP0 as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush
       is_mode is_wrap is_wbits is_head is_check is_window_blk is_window iset_mode ir_put ir_out ir_left irset_bits irset_hold] in *.
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  clear Pw P4 P5 PHW PFB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { clear - HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo).
    unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  destruct HL as (m & -> & HMEM & HA). unfold TMF in HQ. hred_in HQ.
  destruct HQ as (E26 & E1 & E10 & E30 & E31 & E28 & E7 & E27 & E29). subst. hred.
  pose proof HMEM as ((r0 & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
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
  unfold PC_FL_F.
  zs. zs. if_true. zs. zs. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zs. clear XOS XSEP.
  eapply (tmA_on0 X (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
  + eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
  + unfold hhome; hred; repeat split; ireg.
  + hred; ireg.
  + exact XO0.
  + exact HS.
  + exact REGS0.
  + exact HP0.
  + reflexivity.
  + exact HLEN.
  + cbn. lia.
Qed.
(** from         past NEEDBITS 16 (hold < 2^16): flags := hold, the method byte, the reserved flags (both BAD exits
    leave through         to the loop head        ), then state->head is NULL, the header crc, and the join        .
    r0 is a register file at which PATGz holds (the pre-NEEDBITS one; at FLAGS r itself has 16 bits) *)
Lemma flA_ck : forall X s c r0 r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_FL_T q ms -> OSQ X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r0) -> ir_put r = ir_put r0 -> ir_out r = ir_out r0 -> ir_left r = ir_left r0 ->
  is_mode s = FLAGS -> 0 <= is_length s < 2^32 -> ir_hold r < 65536 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (fl_resA s c r) ms' /\ LINV X (wof (fl_resA s c r))) ms.
Proof.
  intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP EPUT EOUT ELEFT HM HLEN HH.
  pose proof HP as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite <- EPUT in P7. rewrite <- EOUT, <- ELEFT in P8.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  assert (WR : 0 <= is_wrap s < 2^8) by (destruct Pw as [E|E]; rewrite E; lia).
  assert (SW : swrap32 (ir_hold r) = ir_hold r) by (apply swrap32_id; lia).
  pose proof (land_upperA (ir_hold r) 255 ltac:(lia)) as L255.
  pose proof (land_upperA (ir_hold r) 57344 ltac:(lia)) as L57.
  pose proof (land_upperA (ir_hold r) 512 ltac:(lia)) as L512r.
  clear Pw P4 P5 PHW PFB.
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  unfold fl_resA, fl_s2, fl_s1. rewrite !SW.
  destruct HL as (m & -> & HMEM & HA).
  unfold OSQ, hhome in HQ. hred_in HQ. destruct HQ as (E26 & E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  pose proof HMEM as ((r0' & j0 & j112 & j512 & j520 & (Fin & Fout & Fput & Fret) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (hc_W X) m) as MU. pose proof (wmono_refl asegs m) as WM.
  assert (AM : forall m', munch (hc_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (hc_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (hc_W_client RT X Σ XO HS)]. }
  assert (AM2 : forall m', munch ((ix_Fr X + 32, ix_Fr X + 36) :: hc_W X) m m' -> wmono asegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' ((ix_Fr X + 32, ix_Fr X + 36) :: hc_W X) (ix_lo X) HA);
      [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_hb RT X Σ (hc_W X) XO HS (hc_W_client RT X Σ XO HS))]. }
  unfold hc_W in MU, AM, AM2.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_FL_T.
  (*        : the flags' shadow; a1 := hold & 255; a2 := 8; sw s10 (flags := hold) *)
  zs. zs. zs. zs. if_true.
  zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
    OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zs. clear XOS XSEP.
  zs.
  br_cases KM; rewrite ?unsigned_lit in KM by lia.
  - (* the method byte is not 8: BAD "unknown compression method" (       ; mode := BAD at        ; the loop head) *)
    replace (Z.land (ir_hold r) 255 =? Z_DEFLATED) with false by (symmetry; apply Z.eqb_neq; unfold Z_DEFLATED; exact KM).
    cbn [negb].
    pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
    unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
    zs. zs. zs. zs. zs. if_true.
    zs. zs. zs. zs.
    zs. zs. if_false.
    zs. zs. zs. zs.
    clear SEPNI SEPNO XOS XIS XSEP.
    apply evt_done. split.
    + cbn [IPOSTJ]. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      ma_close_imemJ RT AF m c.
    + cbn [wof]. unfold hide in Pisr. right; right.
      eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity| right; left; reflexivity| exact P6
        | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact Pisr].
  -
    replace (Z.land (ir_hold r) 255 =? Z_DEFLATED) with true by (symmetry; apply Z.eqb_eq; unfold Z_DEFLATED; exact KM).
    cbn [negb].
    (*        : a1 := hold & 0xe000; bnez *)
    zs. zs. zs.
    br_cases KF; rewrite ?unsigned_lit in KF by lia.
    + (* reserved flags set: BAD "unknown header flags set" (       ; mode := BAD at        ; the loop head) *)
      replace (Z.land (ir_hold r) 57344 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KF).
      cbn [negb].
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO]. pose proof (xo_os _ XO) as XOS. pose proof (xo_is _ XO) as XIS.
      unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
        OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS, XIS. ix_sepS XO.
      zs. zs. zs. zs. zs. if_true.
      zs. zs. zs. zs.
      zs. zs. if_false.
      zs. zs. zs. zs.
      clear SEPNI SEPNO XOS XIS XSEP.
      apply evt_done. split.
      * cbn [IPOSTJ]. eapply IHEAD_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        ma_close_imemJ RT AF m c.
      * cbn [wof]. unfold hide in Pisr. right; right.
        eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| right; reflexivity| right; left; reflexivity| exact P6
          | reflexivity| reflexivity| reflexivity| exact EPUT| reflexivity| exact EOUT| exact ELEFT| exact Pisr].
    +
      (* no reserved flags:          ; the head pointer's shadow; state->head is NULL;        : hold & 512 *)
      replace (Z.land (ir_hold r) 57344 =? 0) with true by (symmetry; apply Z.eqb_eq; exact KF).
      cbn [negb].
      assert (GZH : Zg_infl_defs.GZF (ir_hold r)).
      { unfold Zg_infl_defs.GZF. split; [|split; [exact KM| exact KF]].
        destruct (Z.eq_dec (ir_hold r) 0) as [E|E]; [rewrite E in KM; discriminate KM| lia]. }
      unfold hcrc_on.
      change (is_flags (iset_flags s (ir_hold r))) with (ir_hold r).
      change (is_wrap (iset_flags s (ir_hold r))) with (is_wrap s).
      rewrite W4.
      assert (L512 : Z.land (ir_hold r) 512 = 0 \/ Z.land (ir_hold r) 512 = 512)
        by (rewrite (Zn_gzh_kit.land_pow2' (ir_hold r) 9 512) by (reflexivity || lia); destruct (Z.testbit (ir_hold r) 9); auto).
      zs.
      zs. zs. zs. zs. if_true.
      zs. zs. zs. rewrite Phd. if_true.
      zs. zs.
      destruct L512 as [H0|H1].
      * (* no header crc: on to the join         *)
        rewrite H0. cbn [Z.eqb negb andb]. if_true.
        eapply (flA_fin X (iset_flags s (ir_hold r)) c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
        -- unfold TMF; hred; repeat split; ireg.
        -- exact XO0.
        -- exact HS.
        -- exact HREGS0.
        -- unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold TIME, FLAGS, HCRC; cbn; lia
             | right; right; exact GZH| exact P6
             | reflexivity| reflexivity| reflexivity| cbn [ir_put irset_bits irset_hold]; exact EPUT| reflexivity
             | cbn [ir_out irset_bits irset_hold]; exact EOUT| cbn [ir_left irset_bits irset_hold]; exact ELEFT| exact Pisr].
        -- cbn [is_length iset_flags]. exact HLEN.
      *
        (* the header crc:         the wrap byte's shadow, wrap & 4 (beqz not taken) *)
        rewrite H1. cbn [Z.eqb negb andb]. if_false.
        zs. zs. zs. zs. if_true.
        rd_subA GA 16%nat 0%nat 1%nat. zs. clear RD.
        zs. zs.
        rewrite zx8_litA by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4.
        if_false.
        (* the fake frame's facts; the hbuf cell at the current memory; the footprint grows by the hbuf *)
        hb_prep RT AF X Σ m XO HS HA.
        assert (LOWSH : shad (ix_Fr X) + 8 <= ix_lo X).
        { first [ clear - XSt XLay XFr SRF; lia
                | pose proof (af_sp0_win RT AF Σ m HA) as SPW; rewrite SP0 in SPW; clear - SPW SRF XSt XFr; unfold STACK_WIN in *; lia ]. }
        lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
          assert (FAKc : ifake X mc)
            by (eapply ifake_munch; [exact FAK| exact MU| exact WM|]; clear - XSt XLay XAs XNo XFr SRF FSS FSA LOWSH; maW_cases; lia) end.
        destruct FAKc as (FK1c & (hb & FHB) & FSH). unfold ifake_sh in FSH.
        lazymatch type of MU with munch ?W ?ma ?mb =>
          assert (MU2 : munch ((ix_Fr X + 32, ix_Fr X + 36) :: W) ma mb)
            by (apply (munch_weaken W); [intros x O; cbn [outside] in O; exact (proj2 O)| exact MU]) end.
        clear MU. rename MU2 into MU.
        apply (id : _ -> hide _) in FSS.
        repeat match goal with Hs : ?a + ?b <= shad (ix_Fr X) \/ _ |- _ =>
          lazymatch a with il_As _ => fail | _ => apply (id : _ -> hide _) in Hs end end.
        apply (id : _ -> hide _) in Pi.
        (*        : spill ra; a0 := hold >> 8; s6 := &check; s3 := its shadow; a1 := the hbuf; sb, sb *)
        zs. zs. zs. zs.   (* [G1] 1.4                                                 (no ra spill) *)
        zs. rewrite ?le1_wz_anyA. try mem_after_store.
        zs. rewrite ?le1_wz_anyA. try mem_after_store.
        (*        : check's shadow; s11 := s5, s5 := t5; a0 := check; a2 := 2; jal crc32 *)
        zs. zs. zs. if_true.
        zs. zs. zs. zs. zs.
        eapply evt_cut.
        { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
            lazymatch goal with H : rw_cells asegs mc (ix_Fr X + 32) (C1 ?b0 :: C1 ?b1 :: ?rest) |- _ =>
              pose proof (hb_bytes2 mc (ix_Fr X + 32) b0 b1 rest H) as BY2;
              eapply (hb_crcA RT AF Σ X mc (is_check s) [b0; b1]);
              [ exact XO | exact HS | exact (AM2 mc MU WM) | assumption
              | first [assumption| exact STK| eapply stk_wmono'; [exact STK| exact WM]]
              | first [exact FSH| assumption]
              | exact BY2 | cbn; lia | lia ] end end. }
        cbv beta. intros ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MUb & WMb & MI2 & STK2).
        rewrite ?EUB in MUb, STK2. rewrite (ret_pc_even (symaddr (Symbols.Asan.s_inflate + 0x2130)%Z)) by lia.
        lazymatch type of MUb with munch _ ?mc _ => transport_after_call_fast asegs mc m2 MUb WMb end. clear MUb WMb.
        lazymatch goal with |- context [crc32_upd ?k ?l] =>
          replace (crc32_upd k l) with (crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
            by (cbn [map]; rewrite !byte_wrap8A; reflexivity) end.
        (*        : check's shadow; sd a0,0(s6) (check := crc); the 9 reloads; at the join         *)
        zs. zs. if_true.
        pose proof (xo_os _ XO) as XOS. unfold
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.P.Z_drep.apart,
          OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
        zs. clear XOS XSEP.
        zs. zs. zs. zs. zs. zs. zs.
        lazymatch goal with H : rw_cells asegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
        change (is_check (iset_flags s (ir_hold r))) with (is_check s).
        assert (EC : forall k l, icrc32_upd k l = crc32_upd k l) by reflexivity. rewrite !EC.
        assert (CKR : 0 <= crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] < 2^32).
        { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Z.FillWinModel.crc32_upd_range.
          intros b Hb. destruct Hb as [<-|[<-|[]]]; apply wrap8_rangeA. }
        eapply (flA_fin X (iset_check (iset_flags s (ir_hold r)) (crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])) c r Σ
                  (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPk_intro; ired; try reflexivity; [| exact (AM2 _ MU WM)].
      (*        's cure (headgzA): hide the disjunctions the group transports do not read, move every group to m2,
         then the window and the fake frame by lia over their own facts, then the K-level close *)
      repeat match goal with Hs : hide (ix_Fr X + 64 <= _ \/ _) |- _ => unfold hide in Hs end.
      unfold hide in Pi.
      pose proof (ix_strm_apart RT AF X Σ m XO HS HA) as [SEPNI SEPNO].
      pose proof (xo_laysep _ XO) as XSEP.
      repeat match goal with Hs : _ <= shad (ix_Fr X) \/ _ |- _ => apply (id : _ -> hide _) in Hs end.
      destruct XFr as (XFr1 & XFr2 & XFr3 & XFr4 & XFr5 & XFr6 & XFr7). apply (id : _ -> hide _) in XFr4.
      destruct XSEP as (XSEP1 & XSEP2 & XSEP3). apply (id : _ -> hide _) in XSEP2. apply (id : _ -> hide _) in XSEP3.
      itr_groupsA MU WM.
      lazymatch goal with |- IMEMK _ _ ?m1 =>
      lazymatch type of MU with munch ?W m m1 =>
        apply (iwin_munch asegs m m1 (ix_L X) _ W) in GW; [| exact MU |];
        [| intros NEw; pose proof (Pwin NEw) as HASW; unfold iwsz; rewrite Pwb, ixP_wb; cbn [disjoint_from];
           repeat (match goal with |- _ /\ _ => split end); try exact I; try zsepA; try isep;
           pose proof (XFr7 HASW) as XFrW; assert (P2W : 0 <= 2 ^ ix_wb X) by (apply Z.pow_nonneg; lia);
           clear - XFrW P2W; lia ];
        assert (FAK2 : ifake X m1);
        [ eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption];
          unfold hide in XFr4; repeat match goal with Hs : hide (_ <= shad (ix_Fr X) \/ _) |- _ => unfold hide in Hs end;
          clear - XSt XLay XAs XNo XFr1 XFr2 XFr3 XFr4 XFr5 XFr6 SRF FSS FSA LOWSH; maW_cases; split; lia
        | hk_close RT AF X Σ m m1 MU WM XO HS HA FAK2 ]
      end end.
        -- unfold TMF; hred; repeat split; ireg.
        -- exact XO0.
        -- exact HS.
        -- exact HREGS0.
        -- unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HP| reflexivity| reflexivity| reflexivity| left; unfold TIME, FLAGS, HCRC; cbn; lia
             | right; right; exact GZH| cbn [is_check iset_mode iset_check iset_flags]; exact CKR
             | reflexivity| reflexivity| reflexivity| cbn [ir_put irset_bits irset_hold]; exact EPUT| reflexivity
             | cbn [ir_out irset_bits irset_hold]; exact EOUT| cbn [ir_left irset_bits irset_hold]; exact ELEFT| exact Pisr].
        -- cbn [is_length iset_check iset_flags]. exact HLEN.
Qed.
(** FLAGS's entry        : bits > 15 cannot happen (PATGz: FLAGS has 0 or 8 bits); three moves into the loop *)
Lemma flA_nbh : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_FLAGS q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> ir_bits r < 16 ->
  evt asegs (NBGk RT X Σ s c (NEEDBITS 16 (mkW s c r)) PC_FL_T (OSQ X)) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc] ms HL HH E26 XO HS HREGS HP HB.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Pin & Pin1 & _). cbn [w_s w_c w_r ixP Z_infl_defs.ix_input] in Pin, Pin1.
  destruct HL as (m & -> & HMEM & HA). unfold hhome in HH. hred_in HH. cbn [h26] in E26.
  destruct HH as (E1 & E10 & E30 & E31 & E28 & E7 & E19 & E27 & E20 & E29). subst. hred.
  unfold PC_FLAGS.
  zs. zs. br_cases K; rewrite ?unsigned_lit in K by lia.
  - exfalso. lia.
  - zs. zs. zs.
    rewrite Zg_infl_defs.NB_top.
    eapply (flA_loop 8%nat X s c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPk_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold hhome; hred; repeat split; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity | hred; reflexivity
      | exact XO | exact HS | exact HREGS | exact Pin | exact Pin1 | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

Lemma flA_core : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_FLAGS q ms -> hhome X r q ->
  h26 q = wz (il_NI (ix_L X) + ir_next r) ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = FLAGS -> 0 <= is_length s < 2^32 ->
  evt asegs (fun ms' => IPOSTJ RT X Σ (arm_FLAGS (mkW s c r)) ms' /\ LINV X (wof (arm_FLAGS (mkW s c r)))) ms.
Proof.
  intros X s c r Σ q ms HL HH E26 XO HS HREGS HP HM HLEN.
  pose proof HP as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PFB). cbn [w_s w_c w_r] in PFB.
  assert (HB : ir_bits r = 0 \/ ir_bits r = 8) by exact (PFB HM).
  eapply evt_cut; [exact (flA_nbh X s c r Σ q ms HL HH E26 XO HS HREGS HP ltac:(lia))|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_FLAGS_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & HB1 & _).
      eapply Zg_infl_defs.PATGz_pulled16; [exact HP| exact HPL| exact HB1]. }
  rewrite (arm_FLAGS_resA s c r r1 EN).
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & HB24).
  destruct HPL as (k & Hk & _ & _ & _ & EB & _ & HHo & EPUT & ELEFT & _ & EOUT & _).
  assert (B16 : ir_bits r1 = 16) by lia.
  assert (HH16 : ir_hold r1 < 65536) by (rewrite B16 in HHo; change (2^16) with 65536 in HHo; lia).
  exact (flA_ck X s c r r1 Σ q1 ms1 HJ HQ1 XO HS HREGS1 HP EPUT EOUT ELEFT HM HLEN HH16).
Qed.

Lemma arm_FLAGS_okzA : forall flush, arm_stmtzA RT flush FLAGS PC_FLAGS arm_FLAGS.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  unfold arm_entry in HL.
  destruct (ILOOPh_of_ILOOP RT X (mkW s c r) Σ PC_FLAGS _ _ _ _ ms HL) as (q & HQ & _ & _ & _ & E26 & HH).
  exact (flA_core X s c r Σ q ms (ILOOPk_of_ILOOPh RT _ _ _ _ _ _ HQ) HH E26 XO HS HREGS HP HM HLEN).
Qed.
End A_FLAGS.
