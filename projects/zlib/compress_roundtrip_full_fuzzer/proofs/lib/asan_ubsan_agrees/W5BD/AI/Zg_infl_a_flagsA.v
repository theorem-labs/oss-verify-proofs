(* W5BD clone (                       ): W5BR/AI/Zg_infl_a_flagsA.v md5                                  with W5BR -> W5BD (whole identifiers) *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BD twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(*                    (          s1 route (S)+(Z); unit-d's hdr17 list row 10, taken from               ): NEW.
   W5BD/AI/Zg_infl_a_flagsA, inflate's FLAGS arm on RT-both's image (B), over             's n = 0-merged clones
   (pkg-w5bd-ai-r2).  Plan: A's live W5AD/AI/Zg_infl_a_flagsA (5364ffb2), step for step.  B's own template:
               's OS walk at B (w5b/kos2 os0A / osA) for the loop (the r0 form: the frame stays the entry's), and my
   W5BD/AI/Zg_infl_a_timeA (row 9) for the crc tail.
   -         PC_FLAGS: bits > 15 cannot happen (PATGz: FLAGS has 0 or 8 bits); a4 := next (slot 536), a1 := a4,
     a2 / a5 := bits, a0 / s5 := have, then the loop head        ;
   - the loop         (flB_loop): bnez s5 (have) else the dry exit         (next := slot 536 + a0 into slot 536,
     bits := t0 + 8 a0, to the leave); the UBSan pointer check (add a6,a1,1; li a5,2; bgeu), the shadow check, the
     pull (                    ; hold s8 += byte << bits; s5 -= 1), bltu (old bits < 8) back, else        ;
   - the              (flB_ck): flags := hold (       ); the method byte (beq at        ) and the reserved flags
     (bnez at        ), both BAD exits through         (mode := BAD, next := s6 into slot 536) to the loop head;
     else        : state->head is NULL; flags & 512 and wrap & 4: CRC2 into the hbuf (B's UBSan bne at        ) and
     crc32 (       ); then the join        ;
   - the join         (flB_fin): INITBITS, mode := TIME (16209 - 27), a7 := s5, into TIME's NEEDBITS entry        
     (row 9's tmB_on0, at the K-level frame: FLAGS's OK path never writes the frame's next).
   FINAL edition: only RT / AF are Section premises (TIME's OS entry is my W5BD/AI/Zg_infl_a_osKA). *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZChecksum.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.DeflateLz.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeD.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeTY.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateArmLib.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInflateSafeH.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gzh_model.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zn_gzh_kit.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_lvkitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_defsLA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_hbufA.   (* unit-d's row 1 (bd1 15300b3b) *)
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Zg_infl_a_timeA.   (* row 9: tmB_on0, tmW, tm_* helpers *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.B.R_cache_defs_x.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.BOBB.Zg_crc32_ifaceB.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.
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
Local Notation pullr := RefInflateArmLib.pullr.

(** Z.SymEx2Expr.land_upper (A's W5AD/AI flagsA land_upperA, as is) *)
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

(** past NEEDBITS 16 (exactly 16 bits): A's W5AD/AI flagsA fl_resA / arm_FLAGS_resA, as is *)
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

(** a store of a literal (the msg pointer at         /        ): P/Z_dkit's le8_lit / le4_lit / fix_litstore and its
    zs step, local *)
Lemma fl_le8_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 8 z = le8 (wz z).
Proof. intros z Hz. unfold le8, word_to_le_bytes. rewrite unsigned_lit by lia. reflexivity. Qed.
Lemma fl_le4_lit : forall z, 0 <= z < 2^64 -> Z_to_le_bytes 4 z = le4 (wz z).
Proof. intros z Hz. unfold le4. rewrite unsigned_lit by lia. reflexivity. Qed.
Ltac fl_litstore :=
  match goal with
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => rewrite (fl_le8_lit z) by lia
  | |- evt _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => rewrite (fl_le4_lit z) by lia
  end.
Ltac fl_zs := zstep; try (fl_litstore; mem_after_store_opt).

Definition PC_FL_L : Z := 0xa1584.
Definition PC_FL_P : Z := 0xa15b0.
Definition PC_FL_T : Z := 0xa1b44.
Definition PC_FL_J : Z := 0xa3414.

(** at FLAGS's loop head        : ra Fr, t4 the head's shadow index; a0 / t0 r0's have / bits (the dry exit reads them,
    and the frame's next); a1 / a4 the input pointer, a5 / a2 the bits, s5 the have, s8 the hold *)
Definition FLL (X : ictx) (r0 r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h10 q = wz (ir_have r0) /\ h5 q = wz (ir_bits r0)
  /\ h11 q = wz (il_NI (ix_L X) + ir_next r) /\ h14 q = wz (il_NI (ix_L X) + ir_next r)
  /\ h15 q = wz (ir_bits r) /\ h12 q = wz (ir_bits r) /\ h26 q = wz (ir_have r) /\ h23 q = wz (ir_hold r).

(** at FLAGS's             : ra Fr, t4 the head's shadow index, s6 the input pointer, s5 the have, a2 the bits, s8 the
    hold (the frame is still r0's) *)
Definition FLQ (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h25 q = wz (il_NI (ix_L X) + ir_next r1) /\ h26 q = wz (ir_have r1) /\ h12 q = wz (ir_bits r1) /\ h23 q = wz (ir_hold r1).

(** at FLAGS's join         (both crc paths): ra Fr, t4 the head's shadow index, a5 &mode, s6 the input pointer, s5 the
    have *)
Definition FLF (X : ictx) (r1 : iregs) (q : iscrh) : Prop :=
  h1 q = wz (ix_Fr X) /\ h29 q = wz (Z.shiftr (il_As (ix_L X) + 56) 3)
  /\ h15 q = wz (il_As (ix_L X) + 8) /\ h25 q = wz (il_NI (ix_L X) + ir_next r1) /\ h26 q = wz (ir_have r1).

Section B_FLAGS.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

(** FLAGS's NEEDBITS 16 loop (       ):             's osB_loop with B's FLAGS registers (a2 the 32-bit bit count
    beside a5), the r0 form (the dry exit reads the frame's next), exit         *)
Lemma flB_loop : forall f X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_FL_L q ms -> FLL X r0 r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> pulled r0 r -> 0 <= ir_have r0 < 2^31 -> 0 <= ir_bits r0 ->
  PATGz X (mkW s c r) ->
  ir_bits r < 16 -> 16 <= ir_bits r + 8 * Z.of_nat f ->
  evt bsegs (NBGq RT X Σ s c r0 (NEEDBITS_k f 16 (mkW s c r)) PC_FL_T (FLQ X)) ms.
Proof.
  induction f as [|f IH]; intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HPL0 HAV0 HB0 HP HB Hf.
  { exfalso. cbn [Z.of_nat] in Hf. lia. }
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  destruct HL as (m & -> & HMEM & HA). unfold FLL in HQ. hred_in HQ.
  destruct HQ as (E1 & E29 & E10 & E5 & E11 & E14 & E15 & E12 & E20 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof (Rin (ir_next r)) as RBy. pose proof (Zg_infl_defs.REGS_hold64 c r HREGS) as RH64.
  pose proof (Zg_infl_defs.pulled_cursor r0 r HPL0) as (PC1 & PC2 & PC3 & PC4 & PC5).
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  assert (HAV : ir_have r < 2^31) by lia.
  apply (id : _ -> hide _) in RH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r0) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (av8_zlength (ix_input X) (arr_len (ix_input X)) ltac:(lia)) as LIN.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide. unfold PC_FL_L.
  zstep. br_cases K2.
  2:{
    assert (H0 : ir_have r = 0) by lia.
    rewrite (Zg_infl_defs.NB_dry f 16 s c r) by lia.
    zrun_to PC_LEAVE.
    rewrite ?(stub_zx32 (ir_have r0)) in FRM by lia. rewrite ?(stub_shl3 (ir_have r0)) in FRM. rewrite ?(stub_shl3 (ir_have r0)).
    rewrite ?(R_cache_defs_x.shl32_shr32 (ir_have r0)) in FRM by lia. rewrite ?(OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BD.AI.Z_infl_c_tabA.shl32_shr32 (ir_have r0)) in FRM by lia.
    unfold hide in RH.
    apply evt_done. right. exists r. split; [reflexivity|].
    rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in *.
    replace (il_NI (ix_L X) + ir_next r0 + ir_have r0) with (il_NI (ix_L X) + ir_next r) in FRM by lia.
    eapply ILEAVE_intro; ired; try reflexivity; [ireg .. | | exact (AM _ MU WM)].
    lv_close_imeml RT AF m c.
    all: ireg. }

  assert (NXT : 0 <= ir_next r < arr_len (ix_input X)) by (rewrite <- Pin; lia).
  unfold hide in RH.
  destruct (Zg_infl_defs.pull_step c r r HREGS (proj1 RB) (pulled_refl r Rh (conj RB RH)) ltac:(lia) ltac:(lia)) as (HREGS1 & HPL1 & E1 & E2 & E5 & E6 & E3 & E4 & E7 & E8 & E9 & RH1).
  pose proof (pulled_trans r0 r (pullr c r) HB0 HPL0 HPL1) as HPL01.
  apply (id : _ -> hide _) in RH.
  zrun_to 0xa15a8. br_true. zrun_to 0xa15a8.   (* the UBSan pointer check         (bgeu a6,a5 with a5 = 2): br_true *)
  destruct (xo_nich _ XO) as (p & k & INp & Hp1 & Hp2 & _).
  pose proof (proj2 (af_acc_live RT AF Σ m p k HA ltac:(rewrite LV; exact INp))) as ACC.
  destruct (ACC (il_NI (ix_L X) + ir_next r - p) ltac:(lia)) as (b & BY & SHOK). clear ACC.
  replace (p + (il_NI (ix_L X) + ir_next r - p)) with (il_NI (ix_L X) + ir_next r) in BY, SHOK by lia.
  assert (BB : bv_unsigned b < 8) by (destruct SHOK as [H|H]; lia).
  unfold shad in BY.
  pose proof (u8ro_read bsegs m ((il_NI (ix_L X) + ir_next r) / 8 + SHB) [b] 0 b (wz (Z.shiftr (il_NI (ix_L X) + ir_next r) 3 + SHB)) BY eq_refl ltac:(lia)
                ltac:(unfold wa; f_equal; rewrite Z.shiftr_div_pow2 by lia; unfold SHB; lia)) as RD.
  clear Hp1 Hp2 INp.
  zstep. rewrite (sxb_small b) by lia. clear RD BY.
  with_regs ltac:(fun x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 =>
    lazymatch goal with |- evt ?sg ?Q (MS _ ?F _ ?fc ?rv ?mm ?ro) =>
      assert (PULL : forall y15 y17 : word,
        evt sg Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 y15 x16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz PC_FL_P) fc rv mm ro)) end).
  { intros y15 y17. unfold PC_FL_P. pose proof IN as INu. unfold iin in INu.
    pose proof (u8ro_read bsegs m _ _ (ir_next r) _ (wa (il_NI (ix_L X) + ir_next r)) INu (av8_nth _ _ _ NXT) ltac:(lia) eq_refl) as RD. clear INu.
    zstep. zstep. clear RD. zrun_to 0xa15d8. rewrite <- Pin. rewrite !pull_shift by lia. rewrite ?swrap32_small by lia.
    zstep. br_cases K3.
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. unfold hide in RH.
      assert (HB1 : ir_bits (pullr c r) < 16) by (rewrite E6; lia).
      assert (HP1 : PATGz X (mkW s c (pullr c r))).
      { split; [| exact HBK]. exact (Zg_infl_defs.PATGz_pulled16 _ s c r (pullr c r) HPz HPL1 HB1). }
      eapply (IH X s c r0 (pullr c r) Σ);
                 [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
                 | unfold FLL; hred; rewrite E1, E2, E5, E6; repeat split; ireg
                 | exact XO | exact HS | exact HREGS1 | exact HPL01 | exact HAV0 | exact HB0
                 | exact HP1
                 | exact HB1 | rewrite E6; rewrite Nat2Z.inj_succ in Hf; lia ].
    *
      rewrite (Zg_infl_defs.NB_pull f 16 s c r) by lia. rewrite (Zg_infl_defs.NB_done f 16 s c (pullr c r)) by (rewrite E6; lia).
      zstep. apply evt_done. left. eexists (pullr c r), _. split; [reflexivity|].
      split; [eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]|].
      unfold hide in RH. unfold FLQ. hred. rewrite ?E1, ?E2, ?E5, ?E6. repeat split; ireg. }
  zstep. destruct SHOK as [G0 | (Gb1 & Gb2)].
  - rewrite G0. if_false. apply PULL.
  - ifT. zstep. zstep.
    replace (Z.land (il_NI (ix_L X) + ir_next r) 7) with ((il_NI (ix_L X) + ir_next r) mod 8) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; reflexivity).
    ifT_s. apply PULL.
Qed.

(** FLAGS's entry        : bits > 15 cannot happen (PATGz: FLAGS has 0 or 8 bits); six moves into the loop *)
Lemma flB_nb16 : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_FLAGS x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = FLAGS ->
  evt bsegs (NBGq RT X Σ s c r (NEEDBITS 16 (mkW s c r)) PC_FL_T (FLQ X)) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP HM.
  unfold arm_entry in HL. destruct HL as (x6 & x7 & x13 & x14 & x16 & x19 & x20 & x25 & x22 & x28 & x30 & x31 & F & fc & m & -> & HMEM & HA). cbn [w_s w_c w_r] in *.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. cbn [w_s w_c w_r] in *.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & _ & _ & _ & _ & PFB).
  cbn [w_s w_c w_r Z_infl_defs.ix_input Z_infl_defs.ix_hasw ixP] in Pin, Pin1, PFB.
  assert (HB : ir_bits r = 0 \/ ir_bits r = 8) by exact (PFB HM).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  apply (id : _ -> hide _) in RH.
  zhide. unfold PC_FLAGS.
  zstep. zstep. br_cases K; rewrite ?unsigned_lit in K by lia.
  - exfalso. lia.
  - (* bits <= 15: a4 := next, a1 := a4, a2 / a5 := bits, a0 / s5 := have, the loop head *)
    zrun_to PC_FL_L.
    rewrite Zg_infl_defs.NB_top. unfold hide in RH.
    eapply (flB_loop 8%nat X s c r r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _));
      [ eapply ILOOPh_intro; try reflexivity; [exact HMEM| exact HA]
      | unfold FLL; hred; repeat split; reflexivity
      | exact XO | exact HS | exact HREGS | exact (pulled_refl r Rh (conj RB RH)) | lia | lia | exact HP | lia
      | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia ].
Qed.

(** FLAGS's join         (both crc paths): mode's shadow, INITBITS (t0 := 0, s8 := 0), mode := TIME (       ),
    a7 := s5, into TIME's NEEDBITS entry         (row 9's tmB_on0) *)
Lemma flB_fin : forall X s c r Σ q ms,
  ILOOPk RT X (mkW s c r) Σ PC_FL_J q ms -> FLF X r q ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0)) -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_TIME (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0))) ms'
                        /\ LINV X (wof (arm_TIME (mkW (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0))))) ms.
Proof.
  intros X s c r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ XO HS HREGS HP0 HLEN.
  pose proof XO as XO0.
  pose proof HP0 as (HPz0 & HBK0).
  pose proof HPz0 as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush
       is_mode is_wrap is_wbits is_head is_check is_window_blk is_window iset_mode ir_put ir_out ir_left irset_bits irset_hold] in *.
  apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  apply (id : _ -> hide _) in RH.
  assert (REGS0 : REGS c (irset_bits (irset_hold r 0) 0)).
  { clear - HREGS. destruct HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & _ & Rin & Rli & Rlo).
    unfold REGS, HB. ired. change (2 ^ 0) with 1.
    split; [exact Rn|]. split; [exact Rh|]. split; [exact Rnh|]. split; [exact Rp|]. split; [exact Rl|]. split; [exact Rpl|].
    split; [lia|]. split; [exact Rin|]. split; [exact Rli| exact Rlo]. }
  destruct HL as (m & -> & HMEM & HA). unfold FLF in HQ. hred_in HQ.
  destruct HQ as (E1 & E29 & E15 & E26 & E20). subst. hred.
  pose proof HMEM as ((r0f & j0 & j8 & j16 & j232 & j320 & j544 & j552 & (Fin & Fout & Fput & Fret & Fleft) & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite Fin, Fout, Fput, Fret, Fleft in FRM. unfold iout in OUT. cbn [w_s w_c w_r] in *.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (ix_Wf X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_Wf RT X Σ XO HS)]. }
  unfold ix_Wf in MU, AM.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_FL_J.
  zrun_to 0xa3434.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zstep. clear XOS XSEP.
  zrun_to PC_TM_P0.
  eapply (tmB_on0 RT AF X (iset_mode s TIME) c (irset_bits (irset_hold r 0) 0) Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
  + eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
  + unfold TMP0; hred; repeat split; ireg.
  + exact XO0.
  + exact HS.
  + exact REGS0.
  + exact HP0.
  + reflexivity.
  + exact HLEN.
  + cbn. lia.
Qed.

(** from         past NEEDBITS 16 (hold < 2^16), the frame r0's: flags := hold, the method byte, the reserved flags
    (both BAD exits through        : mode := BAD, the frame's next := s6, the loop head), then state->head is NULL, the
    header crc, and the join         *)
Lemma flB_ck : forall X s c r0 r Σ q ms,
  ILOOPh RT X (mkW s c r0) Σ PC_FL_T q ms -> FLQ X r q -> pulled r0 r ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r0) ->
  is_mode s = FLAGS -> 0 <= is_length s < 2^32 -> ir_hold r < 65536 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (fl_resA s c r) ms' /\ LINV X (wof (fl_resA s c r))) ms.
Proof.
  intros X s c r0 r Σ [x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x25 x26 x28 x29 x30 x31 F fc] ms HL HQ HPL0 XO HS HREGS HP HM HLEN HH.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (Pw & Pwb & Phd & P4 & P5 & P6 & P7 & P8 & Pwin & Pin & Pin1 & Pout & Pout1 & Pisr & POTH & PFB).
  cbn [w_s w_c w_r ixP Z_infl_defs.ix_L Z_infl_defs.ix_input Z_infl_defs.ix_rest0 Z_infl_defs.ix_hasw Z_infl_defs.ix_flush] in *.
  pose proof (Zg_infl_defs.pulled_eqs r0 r HPL0) as (Qp & Ql & Qi & Qo & Qr).
  rewrite <- Qp in P7. rewrite <- Qo, <- Ql in P8.
  pose proof HREGS as (Rn & Rh & Rnh & Rp & Rl & Rpl & [RB RH] & Rin & Rli & Rlo).
  assert (RH64 : 0 <= ir_hold r < 2^64) by exact (Zg_infl_defs.REGS_hold64 c r HREGS).
  assert (HAV : ir_have r < 2^31) by (rewrite Pin in Rnh; lia).
  assert (W4 : Z.land (is_wrap s) 4 = 4) by (destruct Pw as [E|E]; rewrite E; reflexivity).
  assert (WR : 0 <= is_wrap s < 2^8) by (destruct Pw as [E|E]; rewrite E; lia).
  assert (SW : swrap32 (ir_hold r) = ir_hold r) by (apply swrap32_id; lia).
  pose proof (land_upperA (ir_hold r) 255 ltac:(lia)) as L255.
  pose proof (land_upperA (ir_hold r) 57344 ltac:(lia)) as L57.
  pose proof (land_upperA (ir_hold r) 512 ltac:(lia)) as L512r.
  clear Pw P4 P5 PFB.
  pose proof XO as XO0. pose proof HREGS as HREGS0.
  unfold fl_resA, fl_s2, fl_s1. rewrite !SW.
  destruct HL as (m & -> & HMEM & HA).
  unfold FLQ in HQ. hred_in HQ. destruct HQ as (E1 & E29 & E26 & E20 & E12 & E23). subst. hred.
  pose proof HMEM as ((j0 & j8 & j16 & j232 & j320 & j544 & j552 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0).
  unfold iframe_cells, islots in FRM. cbv zeta in FRM. rewrite <- Qp, <- Ql, <- Qi, <- Qo, <- Qr in FRM.
  unfold iout in OUT. rewrite <- Qp in OUT. cbn [w_s w_c w_r] in *.
  apply (id : _ -> hide _) in RH. apply (id : _ -> hide _) in Pisr. apply (id : _ -> hide _) in POTH.
  ix_openk XO. pose proof HS as (LV & FRS & SP0).
  assert (EUB : bv_unsigned (wz (ix_spb X)) = ix_spb X) by (apply unsigned_lit; unfold STACK_WIN in *; lia).
  assert (IN' : In (il_As (ix_L X), 7176) (rt_live RT Σ)) by (rewrite LV; exact (proj2 (proj2 (proj2 XAs)))).
  pose proof (Z_infl_defs.iout_bytes_length (ix_rest0 X) c (ir_put r) ltac:(lia)) as LOB. apply (f_equal Z.of_nat) in LOB.
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. unfold SHB, K_HIGH_SHADOW_hi in SR.
  pose proof (munch_refl (tmW X) m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (AM : forall m', munch (tmW X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' (tmW X) (ix_lo X) HA); [rewrite SP0; lia| exact MU'| exact WM'| exact (tmW_client RT X Σ XO HS)]. }
  assert (AM2 : forall m', munch ((ix_Fr X + 32, ix_Fr X + 36) :: tmW X) m m' -> wmono bsegs m m' -> ART RT Σ m').
  { intros m' MU' WM'. apply (ART_of_munch RT AF Σ m m' ((ix_Fr X + 32, ix_Fr X + 36) :: tmW X) (ix_lo X) HA);
      [rewrite SP0; lia| exact MU'| exact WM'| exact (wclient_hb RT X Σ (tmW X) XO HS (tmW_client RT X Σ XO HS))]. }
  unfold tmW in MU, AM, AM2.
  destruct ST as [GA GT Gl Gw Gc GW ARR LAY]. unfold isA, isA_cells in GA. cbn [Z_irep.win_addr ZG_irep.cp_addr] in GA.
  destruct ZS as (p1 & p2 & dt & p3 & resv & ZS). unfold izs_call_cells, izs_priv_cells in ZS.
  cbn [app ii_zcalloc ii_zcfree haII Z_irep.il_As Z_irep.il_NI Z_irep.il_NO imsg_ptr] in ZS.
  zhide.
  unfold PC_FL_T.
  (*        : a0 := &flags; the flags' shadow; a1 := hold & 255 (zext.b); a3 := 8; sw s8 (flags := hold); a5 := &mode *)
  zrun_to 0xa1b64.
  pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
  zstep. clear XOS XSEP.
  zstep. zstep.
  br_cases KM; rewrite ?unsigned_lit in KM by lia.
  - (* the method byte is 8 (beq taken):        , the reserved flags *)
    replace (Z.land (ir_hold r) 255 =? Z_DEFLATED) with true by (symmetry; apply Z.eqb_eq; unfold Z_DEFLATED; exact KM).
    cbn [negb].
    (*        : a1 := hold & 0xe000; bnez *)
    zstep. zstep. zstep.
    br_cases KF; rewrite ?unsigned_lit in KF by lia.
    + (* reserved flags set: BAD "unknown header flags set" (       ; mode := BAD at        ; the loop head) *)
      replace (Z.land (ir_hold r) 57344 =? 0) with false by (symmetry; apply Z.eqb_neq; exact KF).
      cbn [negb].
      (*        : &strm->msg's shadow; strm->msg := "unknown header flags set" (       , B's headzA pattern) *)
      zrun_to 0xa1ba4.
      pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. fl_zs. clear SEPNO.
      (* [B14         rows8] 1.4:         mode's shadow;           (1.3.1 jumped to the join that is 1.4's        ):
         ld 488; mode := BAD (       ); the frame's next := s9;          : a7 := s10; t0 := a2; j the loop head *)
      zrun_to 0xa2cdc.
      pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS.
      fl_zs. clear XOS XSEP.
      zrun_to PC_DISPATCH.
      apply evt_done. split.
      * apply IPOSTJ_of_IPOST. cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
        ma_close_imem RT AF m c.
      * cbn [wof]. unfold hide in Pisr. right; right. split.
        -- eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| right; reflexivity| right; left; reflexivity| exact P6
             | reflexivity| reflexivity| reflexivity| exact Qp| reflexivity| exact Qo| exact Ql| exact Pisr].
        -- exact (bk_ok_mode_hdrT (iset_flags s (ir_hold r)) BAD HBK ltac:(cbn [is_mode iset_flags]; rewrite HM; reflexivity) eq_refl).
    + (* no reserved flags:          ; the head pointer's shadow; state->head is NULL;        : hold & 512 *)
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
      zrun_to 0xa3344. zstep. rewrite Phd. if_true.
      zstep. zstep.
      destruct L512 as [H0|H1].
      * (* no header crc: on to the join         *)
        rewrite H0. cbn [Z.eqb negb andb]. if_true.
        eapply (flB_fin X (iset_flags s (ir_hold r)) c r Σ (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPk_intro; ired; try reflexivity; [ma_close_imemk RT AF m c| exact (AM _ MU WM)].
        -- unfold FLF; hred; repeat split; ireg.
        -- exact XO0.
        -- exact HS.
        -- exact HREGS0.
        -- split; [| exact (bk_ok_mode_hdrT (iset_flags s (ir_hold r)) TIME HBK ltac:(cbn [is_mode iset_flags]; rewrite HM; reflexivity) eq_refl)].
           unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold TIME, FLAGS, HCRC; cbn; lia
             | right; right; exact GZH| exact P6
             | reflexivity| reflexivity| reflexivity| cbn [ir_put irset_bits irset_hold]; exact Qp| reflexivity
             | cbn [ir_out irset_bits irset_hold]; exact Qo| cbn [ir_left irset_bits irset_hold]; exact Ql| exact Pisr].
        -- cbn [is_length iset_flags]. exact HLEN.
      *
        (* the header crc:         the wrap's shadow, the wrap byte, wrap & 4 (beqz not taken) *)
        rewrite H1. cbn [Z.eqb negb andb]. if_false.
        zrun_to 0xa3398.
        rd_subA GA 16%nat 0%nat 1%nat. zstep. clear RD.
        zstep. zstep.
        rewrite tm_zx8_lit by lia. rewrite (Z.mod_small (is_wrap s) (2^8)) by lia. rewrite W4.
        if_false.
        apply (id : _ -> hide _) in H1.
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
        (*        : a0 := -1; a1 := the hbuf (slot 160); sb s8 (the hold's byte 0); B's UBSan bne a1,a0 *)
        zstep. zstep. zstep. rewrite ?tm_le1_wz. try mem_after_store.
        zstep. br_true.
        (*        : a0 := hold >> 8; a1 := &check; s3 := its shadow address; a1 := the hbuf; sb a0,1(a1) *)
        zstep. zstep. zstep. zstep. zstep. rewrite ?tm_le1_wz. try mem_after_store.
        (*        : check's shadow; s7 := t4; a0 := check; a2 := 2; a1 := the hbuf; jal crc32 *)
        zrun_to 0xa33e0.
        zstep. zstep. zstep. zstep. zstep.
        eapply evt_cut.
        { lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mc _) =>
            lazymatch goal with H : rw_cells bsegs mc (ix_Fr X + 32) (C1 ?b0 :: C1 ?b1 :: ?rest) |- _ =>
              pose proof (hb_bytes2 mc (ix_Fr X + 32) b0 b1 rest H) as BY2;
              eapply (hb_crcA RT AF Σ X mc (is_check s) [b0; b1]);
              [ exact XO | exact HS | exact (AM2 mc MU WM) | assumption
              | first [assumption| exact STK| eapply stk_wmono'; [exact STK| exact WM]]
              | first [exact FSH| assumption]
              | exact BY2 | cbn; lia | lia ] end end. }
        cbv beta. intros ms2 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MUb & WMb & MI2 & STK2).
        rewrite ?EUB in MUb, STK2. rewrite (ret_pc_even 0xa33f4) by lia.
        lazymatch type of MUb with munch _ ?mc _ => transport_after_call_fast bsegs mc m2 MUb WMb end. clear MUb WMb.
        lazymatch goal with |- context [crc32_upd ?k ?l] =>
          replace (crc32_upd k l) with (crc32_upd k [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])
            by (cbn [map]; rewrite !tm_byte_wrap8; reflexivity) end.
        (*        : check's shadow; a1 := &check; sd a0,0(a1) (check := crc); ra := Fr, a5 := &mode, t4 := s7 *)
        zstep. zstep. if_true.
        zstep.
        pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS. ix_sepS XO.
        zstep. clear XOS XSEP.
        zrun_to PC_FL_J.
        lazymatch goal with H : rw_cells bsegs _ (ix_Fr X + 32) (C1 _ :: C1 _ :: _) |- _ => hb_merge_in H end.
        change (is_check (iset_flags s (ir_hold r))) with (is_check s).
        assert (EC : forall k l, icrc32_upd k l = crc32_upd k l) by reflexivity. rewrite !EC.
        assert (CKR : 0 <= crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)] < 2^32).
        { apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.FillWinModel.crc32_upd_range. intros b Hb. destruct Hb as [<-|[<-|[]]]; apply tm_wrap8_range. }
        eapply (flB_fin X (iset_check (iset_flags s (ir_hold r)) (crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])) c r Σ
                  (mkSH _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)).
        -- eapply ILOOPk_intro; ired; try reflexivity; [| exact (AM2 _ MU WM)].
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
             apply (iwin_munch bsegs m m1 (ix_L X) _ W) in GW; [| exact MU |];
             [| intros NEw; pose proof (Pwin NEw) as HASW; unfold iwsz; rewrite Pwb, ixP_wb; cbn [disjoint_from];
                repeat (match goal with |- _ /\ _ => split end); try exact I; try zsepA; try isep;
                pose proof (XFr7 HASW) as XFrW; assert (P2W : 0 <= 2 ^ ix_wb X) by (apply Z.pow_nonneg; lia);
                clear - XFrW P2W; lia ];
             assert (FAK2 : ifake X m1);
             [ eapply ifake_munch_hb; [exact FAK| exact MU| exact WM| | eexists; eassumption];
               unfold hide in XFr4; repeat match goal with Hs : hide (_ <= shad (ix_Fr X) \/ _) |- _ => unfold hide in Hs end;
               clear - XSt XLay XAs XNo XFr1 XFr2 XFr3 XFr4 XFr5 XFr6 SRF FSS FSA LOWSH; maW_cases; split; lia
             | tm_hk_closeK RT AF X Σ m m1 MU WM XO HS HA FAK2 ]
           end end.
        -- unfold FLF; hred; repeat split; ireg.
        -- exact XO0.
        -- exact HS.
        -- exact HREGS0.
        -- split; [| exact (bk_ok_mode_hdrT (iset_check (iset_flags s (ir_hold r)) (crc32_upd (is_check s) [wrap8 (ir_hold r); wrap8 (Z.shiftr (ir_hold r) 8)])) TIME HBK ltac:(cbn [is_mode iset_flags iset_check]; rewrite HM; reflexivity) eq_refl)].
           unfold hide in Pisr. eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| left; unfold TIME, FLAGS, HCRC; cbn; lia
             | right; right; exact GZH| cbn [is_check iset_mode iset_check iset_flags]; exact CKR
             | reflexivity| reflexivity| reflexivity| cbn [ir_put irset_bits irset_hold]; exact Qp| reflexivity
             | cbn [ir_out irset_bits irset_hold]; exact Qo| cbn [ir_left irset_bits irset_hold]; exact Ql| exact Pisr].
        -- cbn [is_length iset_check iset_flags]. exact HLEN.
  - (* the method byte is not 8:          , BAD "unknown compression method" (mode := BAD at        ; the loop head) *)
    replace (Z.land (ir_hold r) 255 =? Z_DEFLATED) with false by (symmetry; apply Z.eqb_neq; unfold Z_DEFLATED; exact KM).
    cbn [negb].
    (*          : &strm->msg's shadow; strm->msg := "unknown compression method" (       , B's headzA pattern) *)
    zrun_to 0xa2cc4.
    pose proof (proj2 (ix_strm_apart RT AF X Σ m XO HS HA)) as SEPNO. ix_sepS XO. fl_zs. clear SEPNO.
    (* [B14         rows8] 1.4:         mode's shadow;         ld 488; mode := BAD (       ); the frame's next := s9;
                : a7 := s10; t0 := a2; j the loop head (1.3.1 went through the join that is 1.4's        ) *)
    zrun_to 0xa2cdc.
    pose proof (xo_os _ XO) as XOS. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P.Z_drep.apart, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5R.P.Z_drep.apart in XOS.
    fl_zs. clear XOS XSEP.
    zrun_to PC_DISPATCH.
    apply evt_done. split.
    + apply IPOSTJ_of_IPOST. cbn [IPOST]. do 5 eexists. eapply ILOOP_intro; ired; try reflexivity; try ireg; [| exact (AM _ MU WM)].
      ma_close_imem RT AF m c.
    + cbn [wof]. unfold hide in Pisr. right; right. split.
      * eapply Zg_infl_defs.PATGz_step; [exact HPz| reflexivity| reflexivity| reflexivity| right; reflexivity| right; left; reflexivity| exact P6
          | reflexivity| reflexivity| reflexivity| exact Qp| reflexivity| exact Qo| exact Ql| exact Pisr].
      * exact (bk_ok_mode_hdrT (iset_flags s (ir_hold r)) BAD HBK ltac:(cbn [is_mode iset_flags]; rewrite HM; reflexivity) eq_refl).
Qed.

(** FLAGS from its arm entry: flB_nb16, then the leave (out of input) or flB_ck *)
Lemma flB_core : forall X s c r Σ x11 x12 ms,
  arm_entry RT X (mkW s c r) Σ PC_FLAGS x11 x12 ms ->
  ix_ok X -> IΣ RT X Σ -> REGS c r -> PATGz X (mkW s c r) -> is_mode s = FLAGS -> 0 <= is_length s < 2^32 ->
  evt bsegs (fun ms' => IPOSTJ RT X Σ (arm_FLAGS (mkW s c r)) ms' /\ LINV X (wof (arm_FLAGS (mkW s c r)))) ms.
Proof.
  intros X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HLEN.
  pose proof HP as (HPz & HBK).
  pose proof HPz as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PFB). cbn [w_s w_c w_r] in PFB.
  assert (HB : ir_bits r = 0 \/ ir_bits r = 8) by exact (PFB HM).
  eapply evt_cut; [exact (flB_nb16 X s c r Σ x11 x12 ms HL XO HS HREGS HP HM)|].
  intros ms1 [(r1 & q1 & EN & HJ & HQ1)|(r1 & EN & HLV)].
  2:{ rewrite (arm_FLAGS_leave s c r _ EN). apply evt_done. split; [exact HLV|]. cbn [wof]. right; right.
      destruct (Zg_infl_defs.NBG_leave_facts c 16 s r r1 HREGS ltac:(lia) EN) as (_ & HPL & HB1 & _).
      split; [eapply Zg_infl_defs.PATGz_pulled16; [exact HPz| exact HPL| exact HB1]| exact HBK]. }
  rewrite (arm_FLAGS_resA s c r r1 EN).
  destruct (Zg_infl_defs.NBG_run_facts c 16 s r r1 HREGS ltac:(lia) EN) as (HREGS1 & HPL & HB16 & HB24).
  pose proof HPL as (k & Hk & _ & _ & _ & EB & _ & HHo & _).
  assert (B16 : ir_bits r1 = 16) by lia.
  assert (HH16 : ir_hold r1 < 65536) by (rewrite B16 in HHo; change (2^16) with 65536 in HHo; lia).
  exact (flB_ck X s c r r1 Σ q1 ms1 HJ HQ1 HPL XO HS HREGS1 HP HM HLEN HH16).
Qed.

(** FLAGS at B's header-arm statement (W5BD/AI/Zg_infl_defsLA.arm_stmtzA), A's name *)
Lemma arm_FLAGS_okzA : forall flush, arm_stmtzA RT flush FLAGS PC_FLAGS arm_FLAGS.
Proof.
  intros flush X [s c r] Σ x11 x12 ms _ HL XO HS HW HT HP HM. cbn [w_s] in HM.
  pose proof HW as (HCORE & HREGS & _). cbn [w_s w_c w_r] in *.
  assert (HLEN : 0 <= is_length s < 2^32) by (destruct HCORE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H); exact H).
  exact (flB_core X s c r Σ x11 x12 ms HL XO HS HREGS HP HM HLEN).
Qed.

End B_FLAGS.
