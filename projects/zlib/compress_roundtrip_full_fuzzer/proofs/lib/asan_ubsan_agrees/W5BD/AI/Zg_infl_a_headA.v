(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_headA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                           md5                                  *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                         md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* unit-d             r9b's W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_headA.v carried to RT-both by hand (headA_gz_stmt at        , the wrap & 2 dispatch at        , headA_raw         ->        , arm_HEAD_okL), replacing           's d28 W5B text (wrap 5 only). Assembled by                                header of W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_head1A.v (md5                                 ), body headA-body-w5b.part (md5                                 ). *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Z_infl_pure3.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_TYPE.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_HDR.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.Z.RefInflateA_HEAD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.AdlerModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_zriA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_lvkitA.   (* [P4R] lv_close_imeml: the hybrid leave frame *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Z_adler32.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.BI.Z_infl_a_headA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_a_typeA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_a_type2A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_head1A.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsLA.   (* [P4R] arm_stmtgLA, LINV, PATGz *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_headzA.   (* [P4R] the zlib path *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.R_cache_defs_x.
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
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= islia.
Local Notation wz := (Z_to_bv 64).
Import Z_infl_c_pure.

(** [P4R] HEAD's gzip branch from         (wrap 6 / 7 and the magic 1f 8b; the bne at         falls through): the window
    bits are kept, check := crc32(0, Z_NULL, 0), CRC2 of the magic in the fake frame's hbuf, INITBITS, mode := FLAGS.
    As in r9b's W5A text, HEAD takes it as a hypothesis (plain twin: W5N Zg_infl_a_head.head_gz) *)
Definition PC_HEAD_G : Z := 0xa2ec0.

Section A_HEAD.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(* W5B keeps the both lineage's r0 form: ILOOPh at the pre-NEEDBITS registers r0 (a register holds r0's next), the
   frame's in / out / ret / put / left agreeing with r *)
Definition headA_gz_stmt : Prop := forall X s c r r0 Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_HEAD_G q ms -> HDQ X (is_wrap s) r q ->
  ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_put r = ir_put r0 -> ir_left r = ir_left r0 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> (is_wrap s = 6 \/ is_wrap s = 7) -> ir_hold r = 35615 ->
  16 <= ir_bits r -> ir_put r = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (ARun tt (mkW (iset_mode (hd_gz_s s (ir_hold r)) FLAGS) c (r00 r))) ms'
                        /\ PATGz X (mkW (iset_mode (hd_gz_s s (ir_hold r)) FLAGS) c (r00 r))) ms.

(** [P4R] HEAD past its NEEDBITS at every wrap 5..7 (RT-both        ..       ): with wrap & 2 and the gzip magic the
    gzip branch (PATGz), else the zlib path from         (Zg_infl_a_headzA, PATG) *)
Lemma headA_core : forall X s c r r0 Σ q ms, headA_gz_stmt ->
  ILOOPh RT X (mkW s c r0) Σ PC_HEAD_J q ms -> HDQ X (is_wrap s) r q ->
  ir_in r = ir_in r0 -> ir_out r = ir_out r0 -> ir_ret r = ir_ret r0 -> ir_put r = ir_put r0 -> ir_left r = ir_left r0 ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> 16 <= ir_bits r -> ir_put r = 0 -> 5 <= is_wrap s <= 7 ->
  evt bsegs (fun ms' => IPOST RT X Σ (hd_res s c r) ms' /\ LINV X (wof (hd_res s c r))) ms.
Proof.
  intros X s c r r0 Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HGZ HL HQ EI EO ER EP EL XO HS HREGS HP HM HB16 HPUT0 WR.
  destruct HL as (m & -> & HMEM & HA). unfold HDQ in HQ. hred_in HQ.
  destruct HQ as (E26 & E20 & E12 & E23 & E13 & E1 & E29). subst x26 x20 x12 x23 x13 x1 x29. hred.
  assert (WLm : Z.land (is_wrap s) 18446744073709551615 = is_wrap s).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64).
  { split; [lia|]. eapply Z.lt_le_trans; [exact (proj2 RH)|]. apply Z.pow_le_mono_r; lia. }
  (*        ..        write only a1 and read a3 / s8: no memory, so the ILOOPh passes through at the next PC *)
  zhide. unfold hd_res. unfold PC_HEAD_J.
  destruct (Z.eqb_spec (Z.land (is_wrap s) 2) 0) as [W2|W2].
  - (* wrap 5: no gzip header;                       ;                    to         *)
    cbn [negb andb].
    zs. rewrite ?WLm, ?W2. zs. first [if_true | br_true].
    eapply evt_mono.
    + eapply (headA_zpath RT AF X s c r r0 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
        [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
        | unfold HDQ; hred; repeat split; reflexivity
        | exact EI | exact EO | exact ER | exact EP | exact EL
        | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HB16 | exact HPUT0 | exact WR ].
    + intros ms' (H1 & H2). split; [exact H1| left; exact H2].
  - (* wrap 6 / 7: beqz not taken;         lui / addiw a1 = 0x8b1f;                    *)
    assert (W2' : Z.land (is_wrap s) 2 = 2).
    { assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct Hw as [E|[E|E]]; rewrite E in W2 |- *; [exfalso; apply W2; reflexivity| reflexivity| reflexivity]. }
    assert (W67 : is_wrap s = 6 \/ is_wrap s = 7).
    { assert (Hw : is_wrap s = 5 \/ is_wrap s = 6 \/ is_wrap s = 7) by lia. destruct Hw as [E|[E|E]]; [rewrite E in W2'; discriminate W2'| left; exact E| right; exact E]. }
    cbn [negb andb].
    zs. rewrite ?WLm, ?W2'. zs. first [if_false | br_false].
    zs. zs. zs. br_cases KM.
    + (* not the magic (bne taken): the zlib path at         *)
      replace (ir_hold r =? 35615) with false by (symmetry; apply Z.eqb_neq; lia).
      eapply evt_mono.
      * eapply (headA_zpath RT AF X s c r r0 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
          [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
          | unfold HDQ; hred; repeat split; reflexivity
          | exact EI | exact EO | exact ER | exact EP | exact EL
          | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact HB16 | exact HPUT0 | exact WR ].
      * intros ms' (H1 & H2). split; [exact H1| left; exact H2].
    + (* the gzip magic 1f 8b (bne falls through to        ) *)
      assert (HH : ir_hold r = 35615) by lia.
      replace (ir_hold r =? 35615) with true by (symmetry; apply Z.eqb_eq; exact HH).
      eapply evt_mono.
      * eapply (HGZ X s c r r0 Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
          [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
          | unfold HDQ; hred; repeat split; reflexivity
          | exact EI | exact EO | exact ER | exact EP | exact EL
          | exact XO | exact HS | exact HREGS | exact HP | exact HM | exact W67 | exact HH | exact HB16 | exact HPUT0 ].
      * intros ms' (H1 & H2). split; [exact H1| right; right; exact H2].
Qed.

(** [P4R] HEAD at wrap 0 (raw, inflateInit2_ windowBits -15..-9) on RT-both:        ..        the shadow of &state->wrap,
                  = wrap (0),                  taken,                  : the shadow of &state->mode, mode := 16209 - 17
    (TYPEDO) at        , j the dispatch        . No NEEDBITS, no header; the flags stay -1 (FLW's raw case) *)
Lemma headA_raw : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_HEAD x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATG X (mkW s c r) -> is_mode s = HEAD -> is_wrap s = 0 ->
  evt bsegs (fun ms' => IPOST RT X Σ (ARun tt (mkW (iset_mode s TYPEDO) c r)) ms' /\ PATG X (mkW (iset_mode s TYPEDO) c r)) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HW0.
  unfold arm_entry in HL. destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0). clear HMEM.
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  apply (id : _ -> hide _) in POW. apply (id : _ -> hide _) in POB. apply (id : _ -> hide _) in RH. clear Rin PHW.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (head_W X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (head_W X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (head_W X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (head_W_client RT X Σ XO HS)]. }
  unfold head_W, ix_WfS, ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA. rewrite HW0 in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_HEAD.
  zs. zs. zs. zs. zs. if_true. zs. zs. first [if_false | br_false].
  zs. zs. zs. zs. if_true. zs. zs.
  pose proof (xo_os _ XO) as XOS. unfold apart in XOS. ix_sepS XO. zs. clear XOS XSEP.
  zs.
  unfold hide in Pwin.
  apply evt_done. split.
  + cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
    (clear - RT AF FRM SAV FAK STK ZS GA GT Gl Gw Gc GW ARR LAY ZSH IN OUT MI CPA WM0 MU WM HA HS XO XSt XLay XAs XNo XNi LOB AM EUB SR IN' Pout Pout1 Pin Pin1 Pwin Pw Pwb Phd HM HW0; ma_close_imem RT AF m c).
  + eapply PATG_step; [exact HP| reflexivity| reflexivity| reflexivity| idtac| unfold TYPEDO, FLAGS, HCRC; cbn; lia| reflexivity ..| idtac| bk_keep].
    * cbn [is_wrap is_flags is_check iset_mode]. destruct Pfl as [Fl|(Fl & _)]; [exact Fl| right; split; [exact HW0| exact Fl]].
    * exact Pisr.
Qed.

(** [P4R] the HEAD arm at PATG, every wrap: raw's wrap 0 (headA_raw), then 5..7 with LINV's post (the gzip magic goes
    to FLAGS, PATGz). r9b's arm_HEAD_okL on RT-both; it replaces the wrap-5-only arm_HEAD_okG *)
Lemma arm_HEAD_okL : forall flush, headA_gz_stmt -> arm_stmtgLA RT flush HEAD PC_HEAD (arm_HEAD ivar_ref).
Proof.
  intros flush HGZ X [s c r] Σ x11 x12 ms _ HL XO HS HW _ HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & HMF & HWF & HWB). cbn [w_s w_c w_r] in *.
  pose proof HP as (Pw & Pwb & Phd & Pfl & Pgz & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & (POB & POW & POL & PNP & PHW) & PBK).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  rewrite (arm_HEAD_eq s c r ltac:(rewrite Pwb; pose proof (xo_wb _ XO); lia)).
  destruct Pw as [W0|Pw].
  { (* raw *)
    rewrite (proj2 (Z.eqb_eq _ _) W0). cbv iota.
    eapply evt_mono; [exact (headA_raw X s c r Σ x11 x12 ms HL XO HS HREGS HP HM W0)|].
    intros ms' (H1 & H2). split; [exact H1| left; exact H2]. }
  assert (WR : 5 <= is_wrap s <= 7) by (destruct Pw as [E|[E|E]]; lia).
  rewrite HM in HWF. unfold WF in HWF. cbn in HWF. destruct HWF as [HOUT HPUT0].
  replace (is_wrap s =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
  eapply evt_cut; [exact (headG_nb16 RT AF X s c r Σ x11 x12 ms HL XO HS HREGS HP WR)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ)|(r1 & EN & HLV)].
  2:{ rewrite EN. apply evt_done. split; [exact HLV|]. cbn [wof]. left.
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & _). exact (PATG_pulledA X s c r r1 HP HPL). }
  rewrite EN.
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & _).
  destruct (Zg_infl_defs.nbG_r1_facts c r r1 16 HREGS1 HPL HB16) as (EI & EO & ER & EP & EL & RB1 & RH164 & RHV1 & RN1).
  assert (HP1 : PATG X (mkW s c r1)) by (eapply PATG_regs; [exact HP| assumption..]).
  exact (headA_core X s c r1 r Σ q1 ms1 HGZ HJ HQ EI EO ER EP EL XO HS HREGS1 HP1 HM HB16 ltac:(rewrite EP; exact HPUT0) WR).
Qed.
End A_HEAD.
