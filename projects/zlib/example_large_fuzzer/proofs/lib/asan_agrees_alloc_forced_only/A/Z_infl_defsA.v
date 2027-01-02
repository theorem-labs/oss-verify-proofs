(* The ASan 1.4 edition of the inflate kit: the arm pcs (1.4 jump table 0x23ab8), the frame (islots: the 1.4 prologue read symbolically), the register file moved by the home permutation (ILOOP / ILEAVE / IRET / IHEAD / hhome / iscrh), the dispatch's two frame slots 488 / 504, ifake's 0x16f2a, the header bound 168.  ILOOP's parameters are the dispatch's writes (x11 x12 x23 = -3 x26 = next_in); 1.3.1's x1 (head >> 3) lives in slot 504. *)
(* reloc-zl14c 945fd611a7e112adcbaa463678f3690c *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* reloc_lits: moved to the unpatched link (asan) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Str_tac Startup_glue.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.P Require Z_infl_defs Z_infl_defs2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface InflateState InflateArms Inflate RefInflateSafeD RefInflateSafeTY RefInflateArmLib.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow R_cache_defs R_isPoisoned R_unwind_chain RT_iface D_defs D_kit D_clx I_lift I_lkit X_atexit Zlib_iface Zh_kit.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import ZG_dview ZG_drep ZG_dkit ZG_irep ZA_kit ZA_ikit ZA_env ZA_ienv Z_dimgA Z_iimgA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZA_INFLATE : Z := 0x9c82c.
Definition PC_DISPATCH : Z := 0x9cc98.
Definition PC_LEAVE : Z := 0xa1388.
Definition PC_EPILOGUE : Z := 0xa16b4.
Definition PC_DEFAULT : Z := 0xa134c.
Definition A_IJUMPTAB : Z := 0x23a4c.
Definition INF_FRAME : Z := 640.

Definition PC_HEAD : Z := 0x9ccf0.     Definition PC_DICTID : Z := 0x9d228.   Definition PC_DICT : Z := 0x9d700.
Definition PC_TYPE : Z := 0x9d7a8.     Definition PC_TYPEDO : Z := 0x9d7b8.   Definition PC_STORED : Z := 0x9d2f8.
Definition PC_COPY_ : Z := 0x9d9f8.    Definition PC_COPY : Z := 0x9da10.     Definition PC_TABLE : Z := 0x9cd80.
Definition PC_LENLENS : Z := 0x9d4c8.  Definition PC_CODELENS : Z := 0x9de88. Definition PC_LEN_ : Z := 0x9f668.
Definition PC_LEN : Z := 0x9f680.      Definition PC_LENEXT : Z := 0x9ce0c.   Definition PC_DIST : Z := 0x9fbe0.
Definition PC_DISTEXT : Z := 0x9cdec.  Definition PC_MATCH : Z := 0xa003c.    Definition PC_LIT : Z := 0x9d1d0.
Definition PC_CHECK : Z := 0x9d370.    Definition PC_LENGTH : Z := 0x9ebfc.   Definition PC_DONE : Z := 0xa1248.
Definition PC_BAD : Z := 0xa137c.      Definition PC_MEM : Z := 0xa1344.

Record ictx : Type := mkIX {
  ix_L : ilay; ix_flush : Z; ix_lo : Z; ix_input : arr; ix_rest0 : list byte; ix_hasw : bool; ix_m0 : mem;
  ix_sp : word; ix_ra : word; ix_gp : word; ix_tp : word;
  ix_s0 : word; ix_s1 : word; ix_s2 : word; ix_s3 : word; ix_s4 : word; ix_s5 : word;
  ix_s6 : word; ix_s7 : word; ix_s8 : word; ix_s9 : word; ix_s10 : word; ix_s11 : word;
  ix_F : bvmap 5 word; ix_fc : bv 32;

  ix_spb : Z; ix_Fr : Z; ix_live : list (Z * Z); ix_cfr : list (Z * nat); ix_sp0 : Z; ix_sf : Z; ix_sk : nat
}.

Definition ixP (X : ictx) : Z_infl_defs.ictx :=
  Z_infl_defs.mkIX (ix_L X) (ix_flush X) (ix_lo X) (ix_input X) (ix_rest0 X) (ix_hasw X) (ix_m0 X) (ix_sp X) (ix_ra X) (ix_gp X) (ix_tp X)
    (ix_s0 X) (ix_s1 X) (ix_s2 X) (ix_s3 X) (ix_s4 X) (ix_s5 X) (ix_s6 X) (ix_s7 X) (ix_s8 X) (ix_s9 X) (ix_s10 X) (ix_s11 X) (ix_F X) (ix_fc X).
Notation PATI X w := (Z_infl_defs.PATI (ixP X) w).
Notation OBYT X w := (Z_infl_defs.OBYT (ixP X) w).
Notation ISR := Z_infl_defs.ISR.
Notation NOPUTb := Z_infl_defs.NOPUTb.
Notation ix_nin X := (arr_len (ix_input X)) (only parsing).

Definition ix_frames (X : ictx) : list (Z * nat) := (ix_Fr X, 0%nat) :: ix_cfr X.

Definition ix_W (X : ictx) : list ivl :=
  [(il_S (ix_L X), il_S (ix_L X) + 112); (il_As (ix_L X), il_As (ix_L X) + ZI_SIZE);
   (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))].

Definition CP (X : ictx) (x : Z) : Prop := aclient (ix_live X) (ix_cfr X) (bv_unsigned (ix_sp X)) x /\ outside (ix_W X) x.

Record ix_ok (X : ictx) : Prop := mkIXok {
  xo_stack : ix_lo X + 0x10100 <= ix_spb X /\ 0x7fff7f800000 <= ix_lo X /\ bv_unsigned (ix_sp X) + 16 <= 2^47 /\ bv_unsigned (ix_sp X) mod 16 = 0
             /\ (ix_spb X = bv_unsigned (ix_sp X) - 640 \/ ix_spb X = bv_unsigned (ix_sp X) - 656) /\ ix_spb X mod 32 = 0
             /\ bv_unsigned (ix_sp X) <= ix_sp0 X /\ ix_sp0 X - STACK_WIN <= ix_lo X;
  xo_lay : 0 < il_S (ix_L X) /\ il_S (ix_L X) mod 8 = 0 /\ il_S (ix_L X) + 112 <= ix_lo X /\ 0x61a000 <= il_S (ix_L X)
           /\ apart (il_S (ix_L X)) 112 (il_As (ix_L X)) ZI_SIZE /\ sh_apart (il_S (ix_L X)) (il_As (ix_L X)) ZI_SIZE /\ sh_apart (il_S (ix_L X)) (il_S (ix_L X)) 112;
  xo_state : 0 < il_As (ix_L X) /\ il_As (ix_L X) mod 16 = 0 /\ il_As (ix_L X) + ZI_SIZE <= ix_lo X /\ In (il_As (ix_L X), ZI_SIZE) (ix_live X);
  xo_ni : 0 < il_NI (ix_L X) /\ 0 <= ix_nin X /\ il_NI (ix_L X) + ix_nin X <= ix_lo X;

  xo_nich : exists p k, In (p, k) (ix_live X) /\ p <= il_NI (ix_L X) /\ il_NI (ix_L X) + ix_nin X <= p + k /\ apart p k (il_As (ix_L X)) ZI_SIZE
                        /\ (ix_hasw X = true -> apart p k (il_Aw (ix_L X)) ZI_WIN);
  xo_no : 0 < il_NO (ix_L X) /\ il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= ix_lo X;

  xo_noch : exists p k, In (p, k) (ix_live X) /\ p <= il_NO (ix_L X) /\ il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= p + k /\ apart p k (il_As (ix_L X)) ZI_SIZE
                        /\ (ix_hasw X = true -> apart p k (il_Aw (ix_L X)) ZI_WIN);
  xo_io : apart (il_NI (ix_L X)) (ix_nin X) (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X)));
  xo_is : apart (il_NI (ix_L X)) (ix_nin X) (il_As (ix_L X)) ZI_SIZE;
  xo_os : apart (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X))) (il_As (ix_L X)) ZI_SIZE;
  xo_win : ix_hasw X = true -> 0 < il_Aw (ix_L X) /\ il_Aw (ix_L X) mod 16 = 0 /\ il_Aw (ix_L X) + ZI_WIN <= ix_lo X /\ In (il_Aw (ix_L X), ZI_WIN) (ix_live X)
           /\ sh_apart (il_S (ix_L X)) (il_Aw (ix_L X)) ZI_WIN /\ apart (il_S (ix_L X)) 112 (il_Aw (ix_L X)) ZI_WIN;
  xo_iw : ix_hasw X = true -> apart (il_NI (ix_L X)) (ix_nin X) (il_Aw (ix_L X)) ZI_WIN;
  xo_ow : ix_hasw X = true -> apart (il_NO (ix_L X)) (Z.of_nat (length (ix_rest0 X))) (il_Aw (ix_L X)) ZI_WIN;
  xo_sw : ix_hasw X = true -> apart (il_As (ix_L X)) ZI_SIZE (il_Aw (ix_L X)) ZI_WIN;

  xo_fr : 0x61a000 <= ix_Fr X /\ ix_Fr X mod 32 = 0 /\ ix_Fr X + 64 <= ix_lo X /\ (ix_Fr X + 64 <= 0x7fff7000 \/ 0x10007fff8000 <= ix_Fr X)
          /\ apart (ix_Fr X) 64 (il_As (ix_L X)) ZI_SIZE /\ apart (ix_Fr X) 64 (il_S (ix_L X)) 112 /\ (ix_hasw X = true -> apart (ix_Fr X) 64 (il_Aw (ix_L X)) ZI_WIN);
  xo_sf : In (ix_sf X, ix_sk X) (ix_cfr X) /\ ix_sf X <= il_S (ix_L X) /\ il_S (ix_L X) + 112 <= ix_sf X + fs_size (ix_sk X) - 8;
  xo_frames : (length (ix_frames X) + 7 <= FRAMES_MAX)%nat;

  xo_tp : ix_tp X = Z_to_bv 64 TP_A
}.

Definition IΣ (RT : rt_sig) (X : ictx) (Σ : rts RT) : Prop :=
  rt_live RT Σ = ix_live X /\ rt_frames RT Σ = ix_frames X /\ rt_sp0 RT Σ = ix_sp0 X.

Definition islots (L : ilay) (flush Fr : Z) (r : iregs) (retw v488 v504 : word) (j0 j112 j512 j520 : list byte) : list cell :=
  let st := il_As L in let sm := il_S L in
  [CB 8 j0; C8 (wz (sm + 32)); C8 (wz (st + 32)); C8 (wz (st + 68)); C8 (wz (st + 680)); C8 (wz (st + 88));
   C8 (wz (st + 80)); C8 (wz (Fr + 32)); C8 (wz (st + 7168)); C8 (wz st); C8 (wz (st + 1384)); C8 (wz (st + 808));
   C8 (wz (st + 160)); C8 (wz (st + 24)); CB 8 j112; C8 (wz (st + 140)); C8 (wz (st + 144)); C8 (wz (st + 152));
   C8 (wz (st + 148)); C8 (wz (st + 76)); C8 (wz (st + 7160)); C8 (wz (flush + -5)); C8 (wz (st + 136)); C8 (wz (st + 120));
   C8 (wz (st + 128)); C8 (wz (st + 112)); C8 (wz (st + 156)); C8 (wz (st + 116)); C8 (wz (sm + 48)); C8 (wz flush);
   C8 (wz (st + 7164)); C8 (wz (st + 72)); C8 (wz (sm + 40)); C8 (wz (st + 96)); C8 (wz (sm + 24)); C8 (wz (sm + 8));
   C8 retw; C8 (wz (st + 48)); C8 (wz (Z.shiftr (sm + 32) 3 + SHB)); C8 (wz (Z.shiftr (sm + 8) 3 + SHB)); C8 (wz (Z.shiftr (st + 96) 3 + SHB)); C8 (wz (Z.shiftr sm 3 + SHB));
   C8 (wz (ir_in r)); C8 (wz (sm + 96)); C8 (wz (st + 12)); C8 (wz (Z.shiftr (sm + 24) 3 + SHB)); C8 (wz (Z.shiftr (st + 104) 3 + SHB)); C8 (wz (st + 104));
   C8 (wz (st + 16)); C8 (wz (st + 40)); C8 (wz (st + 168)); C8 (wz (st + 8)); C8 (wz Fr); C8 (wz (il_NO L + ir_put r));
   C8 (wz (ir_out r)); C8 (wz 18446744073709535436); C8 (wz (Z.shiftr (st + 8) 3 + SHB)); C8 (wz (st + 28)); C8 (wz (st + 108)); C8 (wz 16209);
   C8 (wz (st + 56)); C8 v488; C8 (wz (il_NI L + ir_next r)); C8 v504; CB 8 j512; CB 8 j520;
   C8 (wz Fr)].
Definition iframe_cells (X : ictx) (r : iregs) (retw : word) (j0 j112 j512 j520 : list byte) : list cell :=
  islots (ix_L X) (ix_flush X) (ix_Fr X) r retw (wz (Z.shiftr (il_As (ix_L X) + 108) 3)) (wz (Z.shiftr (il_As (ix_L X) + 56) 3)) j0 j112 j512 j520.

Ltac iframe_red_in H := unfold iframe_cells, islots in H; cbv zeta in H.

Definition iframe (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists j0 j112 j512 j520, rw_cells asegs m (ix_spb X) (iframe_cells X r (wz (ir_ret r)) j0 j112 j512 j520).

Definition iframeL (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists r0 retw v488 v504 j0 j112 j512 j520, ir_in r0 = ir_in r /\ ir_out r0 = ir_out r /\ ir_put r0 = ir_put r
    /\ rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r0 retw v488 v504 j0 j112 j512 j520).

Definition isaved_regs (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Definition isaved_cells (X : ictx) : list cell :=
  isaved_regs (ix_s11 X) (ix_s10 X) (ix_s9 X) (ix_s8 X) (ix_s7 X) (ix_s6 X) (ix_s5 X) (ix_s4 X) (ix_s3 X) (ix_s2 X) (ix_s1 X) (ix_s0 X) (ix_ra X).
Definition isaved (X : ictx) (m : mem) : Prop :=
  rw_cells asegs m (bv_unsigned (ix_sp X) + -104) (isaved_cells X)
  /\ exists jg, rw_cells asegs m (ix_spb X + 536) [CB (Z.to_nat (bv_unsigned (ix_sp X) + -104 - (ix_spb X + 536))) jg].

Definition ifake_sh : list cell :=
  [C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 (-15)); C1 (Z_to_bv 8 4); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13)); C1 (Z_to_bv 8 (-13))].
Definition ifake (X : ictx) (m : mem) : Prop :=
  rw_cells asegs m (ix_Fr X) [C8 (wz 1102416563); C8 (wz 0x16f52); C8 (wz ZA_INFLATE)]
  /\ (exists hb, rw_cells asegs m (ix_Fr X + 32) [CB 4 hb])
  /\ rw_cells asegs m (shad (ix_Fr X)) ifake_sh.

Definition iin (m : mem) (X : ictx) : Prop :=
  u8ro asegs m (il_NI (ix_L X)) (av8 (ix_input X) (arr_len (ix_input X))).
Notation iout_bytes := Z_infl_defs.iout_bytes.
Definition iout (m : mem) (L : ilay) (rest0 : list byte) (c : icall) (put : Z) : Prop :=
  u8arr asegs m (il_NO L) (iout_bytes rest0 c put).

Definition IMEMg (fr : ictx -> iregs -> mem -> Prop) (X : ictx) (w : iw) (m : mem) : Prop :=
  fr X (w_r w) m
  /\ isaved X m /\ ifake X m
  /\ stk asegs m (ix_lo X) (ix_spb X)
  /\ IREP haII asegs m (ix_L X) (w_s w) (w_c w) /\ zsh asegs m (il_S (ix_L X)) 14
  /\ iin m X
  /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
  /\ mem_inv asegs m /\ agree_on (CP X) (ix_m0 X) m /\ wmono asegs (ix_m0 X) m.
Definition IMEM := IMEMg iframe.
Definition IMEML := IMEMg iframeL.

Definition ix_wb (X : ictx) : Z := 15.
Lemma xo_wb : forall X, ix_ok X -> 8 <= ix_wb X <= 15.
Proof. intros X _. unfold ix_wb. lia. Qed.
Notation vmgrow_stable := fdfs_only (only parsing).

Section States.
Variable RT : rt_sig.

Definition ILOOP (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (x11 x12 x23 x26 : word) : machine_state -> Prop :=
  fun ms => exists x5 x6 x13 x14 x15 x16 x17 x22 F fc m,
    ms = MS (mkR (wz (il_As (ix_L X) + 8)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 (wz (il_As (ix_L X) + 56)) (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
                 x11 x12 x13 x14 x15 x16 x17 (wz (il_S (ix_L X))) (wz (ir_bits (w_r w))) (wz (ir_hold (w_r w)))
                 (wz SHB) x22 x23 (wz (shad (ix_Fr X))) (wz (ix_Fr X)) x26
                 (wz (ir_have (w_r w))) (wz (il_As (ix_L X) + 28)) (wz (ir_left (w_r w))) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)))
            F (wz pc) fc None m (seg_rom asegs)
    /\ IMEM X w m /\ ART RT Σ m.

Definition ILEAVE (X : ictx) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x22 x31 F fc m,
    ms = MS (mkR (wz (il_As (ix_L X) + 8)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
                 x11 x12 x13 x14 x15 x16 x17 (wz (il_S (ix_L X))) (wz (ir_bits (w_r w))) (wz (ir_hold (w_r w)))
                 (wz SHB) x22 (wz (ir_ret (w_r w))) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (wz (il_NI (ix_L X) + ir_next (w_r w)))
                 (wz (ir_have (w_r w))) (wz (il_As (ix_L X) + 28)) (wz (ir_left (w_r w))) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) x31)
            F (wz PC_LEAVE) fc None m (seg_rom asegs)
    /\ IMEML X w m /\ ART RT Σ m.

Definition RST (w : iw) : Prop :=
  ic_next_in (w_c w) = ir_next (w_r w) /\ ic_avail_in (w_c w) = ir_have (w_r w) /\ ic_next_out (w_c w) = ir_put (w_r w)
  /\ ic_avail_out (w_c w) = ir_left (w_r w) /\ ir_put (w_r w) = 0.
Definition IRET (X : ictx) (rc : Z) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x26 x27 x28 x29 x30 x31 F fc m,
    ms = MS (mkR x1 (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
                 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 (wz SHB) x22 (wz rc) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) x26
                 x27 x28 x29 x30 x31)
            F (wz PC_EPILOGUE) fc None m (seg_rom asegs)
    /\ IMEML X w m /\ ART RT Σ m /\ (rc = Z_NEED_DICT -> RST w).

Lemma ILOOP_intro : forall X w Σ pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x1 = wz (il_As (ix_L X) + 8) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x7 = wz (il_As (ix_L X) + 56) -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (ix_Fr X) ->
  x18 = wz (il_S (ix_L X)) -> x19 = wz (ir_bits (w_r w)) -> x20 = wz (ir_hold (w_r w)) -> x21 = wz SHB -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) ->
  x27 = wz (ir_have (w_r w)) -> x28 = wz (il_As (ix_L X) + 28) -> x29 = wz (ir_left (w_r w)) -> x30 = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) -> x31 = wz (il_As (ix_L X) + 108) ->
  IMEM X w m -> ART RT Σ m ->
  ILOOP X w Σ pc x11 x12 x23 x26 (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                                     F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOP. do 11 eexists. split; [reflexivity| split; assumption]. Qed.

Lemma ILEAVE_intro : forall X w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x1 = wz (il_As (ix_L X) + 8) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (ix_Fr X) ->
  x18 = wz (il_S (ix_L X)) -> x19 = wz (ir_bits (w_r w)) -> x20 = wz (ir_hold (w_r w)) -> x21 = wz SHB -> x23 = wz (ir_ret (w_r w)) ->
  x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) -> x26 = wz (il_NI (ix_L X) + ir_next (w_r w)) -> x27 = wz (ir_have (w_r w)) ->
  x28 = wz (il_As (ix_L X) + 28) -> x29 = wz (ir_left (w_r w)) -> x30 = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) ->
  IMEML X w m -> ART RT Σ m ->
  ILEAVE X w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (wz PC_LEAVE) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILEAVE. do 15 eexists. split; [reflexivity| split; assumption]. Qed.

Lemma IRET_intro : forall X rc w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (ix_Fr X) ->
  x21 = wz SHB -> x23 = wz rc -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) ->
  IMEML X w m -> ART RT Σ m -> (rc = Z_NEED_DICT -> RST w) ->
  IRET X rc w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (wz PC_EPILOGUE) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold IRET. do 24 eexists. split; [reflexivity|]. split; [assumption| split; assumption]. Qed.

Record iscrh : Type := mkSH {
  h1 : word; h5 : word; h6 : word; h7 : word; h10 : word; h11 : word; h12 : word; h13 : word; h14 : word; h15 : word; h16 : word;
  h17 : word; h19 : word; h20 : word; h22 : word; h23 : word; h26 : word; h27 : word; h28 : word; h29 : word; h30 : word; h31 : word;
  hF : bvmap 5 word; hfc : bv 32 }.

Definition ILOOPh (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (q : iscrh) : machine_state -> Prop :=
  fun ms => exists m,
    ms = MS (mkR (h1 q) (wz (ix_spb X)) (ix_gp X) (ix_tp X) (h5 q) (h6 q) (h7 q) (ix_sp X) (wz (ix_spb X)) (h10 q)
                 (h11 q) (h12 q) (h13 q) (h14 q) (h15 q) (h16 q) (h17 q) (wz (il_S (ix_L X))) (h19 q) (h20 q)
                 (wz SHB) (h22 q) (h23 q) (wz (shad (ix_Fr X))) (wz (ix_Fr X)) (h26 q) (h27 q) (h28 q) (h29 q) (h30 q) (h31 q))
            (hF q) (wz pc) (hfc q) None m (seg_rom asegs)
    /\ IMEM X w m /\ ART RT Σ m.

Lemma ILOOPh_intro : forall X w Σ pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x18 = wz (il_S (ix_L X)) -> x21 = wz SHB -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) ->
  IMEM X w m -> ART RT Σ m ->
  ILOOPh X w Σ pc (mkSH x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x22 x23 x26 x27 x28 x29 x30 x31 F fc)
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz pc) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold ILOOPh. eexists. split; [reflexivity| split; assumption]. Qed.

Definition hhome (X : ictx) (r : iregs) (q : iscrh) : Prop :=
  h1 q = wz (il_As (ix_L X) + 8) /\ h10 q = wz (ix_Fr X) /\ h30 q = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)
  /\ h31 q = wz (il_As (ix_L X) + 108) /\ h28 q = wz (il_As (ix_L X) + 28) /\ h7 q = wz (il_As (ix_L X) + 56)
  /\ h19 q = wz (ir_bits r) /\ h27 q = wz (ir_have r) /\ h20 q = wz (ir_hold r) /\ h29 q = wz (ir_left r).

Lemma ILOOPh_of_ILOOP : forall X w Σ pc x11 x12 x23 x26 ms, ILOOP X w Σ pc x11 x12 x23 x26 ms ->
  exists q, ILOOPh X w Σ pc q ms /\ h11 q = x11 /\ h12 q = x12 /\ h23 q = x23 /\ h26 q = x26 /\ hhome X (w_r w) q.
Proof.
  intros X w Σ pc x11 x12 x23 x26 ms (x5 & x6 & x13 & x14 & x15 & x16 & x17 & x22 & F & fc & m & -> & HM & HA).
  eexists (mkSH _ x5 x6 _ _ x11 x12 x13 x14 x15 x16 x17 _ _ x22 x23 x26 _ _ _ _ _ F fc).
  split; [| cbn [h1 h7 h10 h11 h12 h19 h20 h23 h26 h27 h28 h29 h30 h31]; unfold hhome; cbn; repeat split; reflexivity].
  exists m. split; [reflexivity| split; [exact HM| exact HA]].
Qed.

Definition IPOST (X : ictx) (Σ : rts RT) {A} (res : ares A) : machine_state -> Prop :=
  match res with
  | ARun _ w' => fun ms => exists x11 x12 x23 x26, ILOOP X w' Σ PC_DISPATCH x11 x12 x23 x26 ms
  | ALeave w' => ILEAVE X w' Σ
  | ARet rc w' => IRET X rc w' Σ
  end.

Definition NBJq (X : ictx) (Σ : rts RT) (s : inflate_state) (c : icall) (r : iregs) (n : Z) (pcj : Z) (Q : iregs -> iscrh -> Prop) : machine_state -> Prop :=
  fun ms' =>
    (exists r1 q, NEEDBITS n (mkW s c r) = ARun tt (mkW s c r1)
                  /\ ((r1 = r /\ n <= ir_bits r) \/ (r1 = pullr c r /\ 0 < ir_have r /\ ir_bits r < n <= ir_bits r + 8))
                  /\ ILOOPh X (mkW s c r) Σ pcj q ms' /\ Q r1 q)
    \/ (exists r1, NEEDBITS n (mkW s c r) = ALeave (mkW s c r1) /\ (r1 = r \/ r1 = pullr c r) /\ ILEAVE X (mkW s c r1) Σ ms').

Definition arm_entry (X : ictx) (w : iw) (Σ : rts RT) (PC : Z) (x11 x12 : word) : machine_state -> Prop :=
  ILOOP X w Σ PC x11 x12 (wz (-3)) (wz (il_NI (ix_L X) + ir_next (w_r w))).
Definition arm_stmt (flush M PC : Z) (arm : AM unit) : Prop := forall X w Σ x11 x12 ms,
  ix_flush X = flush -> arm_entry X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATI X w -> is_mode (w_s w) = M ->
  evt asegs (fun ms' => IPOST X Σ (arm w) ms' /\ PATI X (wof (arm w))) ms.

Definition arm_cps (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  fdfs_only PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATI X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOST X Σ' (arm w) ms' /\ PATI X (wof (arm w))) cf).

Hypothesis AF : art_facts RT.

End States.

Ltac hred := cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h22 h23 h26 h27 h28 h29 h30 h31 hF hfc].
Ltac hred_in H := cbn [h1 h5 h6 h7 h10 h11 h12 h13 h14 h15 h16 h17 h19 h20 h22 h23 h26 h27 h28 h29 h30 h31 hF hfc] in H.

Ltac isep_with XO f := let H := fresh "SEP" in pose proof (f _ XO) as H; unfold apart in H; lia.
Ltac isep_win XO f :=
  lazymatch goal with
  | HASW : ix_hasw _ = true |- _ =>
      let H := fresh "SEP" in let H2 := fresh "SEPW" in
      pose proof (f _ XO HASW) as H; pose proof (xo_win _ XO HASW) as H2; unfold apart, sh_apart in H, H2; lia
  end.
Ltac isep :=
  lazymatch goal with
  | XO : ix_ok ?X |- _ =>
      lazymatch goal with
      | |- context [il_Aw (ix_L X)] =>
          lazymatch goal with
          | |- context [il_NO (ix_L X)] => isep_win XO xo_ow
          | |- context [il_NI (ix_L X)] => isep_win XO xo_iw
          | |- context [il_As (ix_L X)] => isep_win XO xo_sw
          | |- _ => isep_win XO xo_sw
          end
      | |- context [il_NO (ix_L X)] =>
          lazymatch goal with
          | |- context [il_NI (ix_L X)] => isep_with XO xo_io
          | |- context [il_As (ix_L X)] => isep_with XO xo_os
          end
      | |- context [il_NI (ix_L X)] =>
          lazymatch goal with
          | |- context [il_As (ix_L X)] => isep_with XO xo_is
          end
      end
  end.

Ltac ix_open XO :=
  let a := fresh "XSt" in let b := fresh "XAs" in let c := fresh "XNi" in let d := fresh "XNo" in let e := fresh "XLay" in let f := fresh "XFr" in
  pose proof (xo_stack _ XO) as a; pose proof (xo_state _ XO) as b; pose proof (xo_ni _ XO) as c; pose proof (xo_no _ XO) as d;
  pose proof (xo_lay _ XO) as e; pose proof (xo_fr _ XO) as f; unfold apart, sh_apart in e, f.

Ltac ireg :=
  first [ reflexivity | f_equal; lia
        | f_equal; rewrite ?bv_swrap32_id, ?wrap32_id, ?wrap64_id by lia; lia
        | apply Z_to_bv_eqm; rewrite ?wrap64_mod, ?wrap32_mod, ?Z.mod_mod by lia; first [ reflexivity | Z.div_mod_to_equations; lia ] ].

Lemma IMEMg_intro : forall fr X w m, fr X (w_r w) m -> isaved X m -> ifake X m -> stk asegs m (ix_lo X) (ix_spb X) ->
  izs haII asegs m (ix_L X) (w_c w) -> IST haII asegs m (ix_L X) (w_s w) -> zsh asegs m (il_S (ix_L X)) 14 -> iin m X ->
  iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w)) ->
  mem_inv asegs m -> agree_on (CP X) (ix_m0 X) m -> wmono asegs (ix_m0 X) m -> IMEMg fr X w m.
Proof. intros. unfold IMEMg, IREP. repeat (split; [first [assumption| split; assumption]|]). assumption. Qed.
Definition IMEM_intro := IMEMg_intro iframe.
Definition IMEML_intro := IMEMg_intro iframeL.

Lemma IMEM_regs : forall X s c r r' m, IMEM X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_ret r' = ir_ret r -> ir_put r' = ir_put r -> ir_next r' = ir_next r ->
  IMEM X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E1 E2 E3 E4 E5. unfold IMEM, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (j0 & j112 & j512 & j520 & HF). exists j0, j112, j512, j520. unfold iframe_cells, islots in *. cbv zeta in HF. cbv zeta.
  rewrite E1, E2, E3, E4, E5. exact HF.
Qed.

Lemma IMEML_of_IMEM : forall X s c r r' m, IMEM X (mkW s c r) m ->
  ir_in r' = ir_in r -> ir_out r' = ir_out r -> ir_put r' = ir_put r -> IMEML X (mkW s c r') m.
Proof.
  intros X s c r r' m (HF & HR) E1 E2 E4. unfold IMEM, IMEML, IMEMg in *. cbn [w_s w_c w_r] in *. split; [| rewrite E4; exact HR].
  destruct HF as (j0 & j112 & j512 & j520 & HF). exists r, (wz (ir_ret r)), (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), (wz (Z.shiftr (il_As (ix_L X) + 56) 3)), j0, j112, j512, j520.
  split; [symmetry; exact E1|]. split; [symmetry; exact E2|]. split; [symmetry; exact E4| exact HF].
Qed.

Definition ix_Wf (X : ictx) : list ivl :=
  [(ix_spb X, ix_spb X + 536); (il_As (ix_L X), il_As (ix_L X) + 168); (il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))].
Definition ix_WfS (X : ictx) : list ivl := (il_S (ix_L X), il_S (ix_L X) + 112) :: ix_Wf X.

Ltac iarm_open HL :=
  let x5 := fresh "x5" in let x6 := fresh "x6" in let x13 := fresh "x13" in let x14 := fresh "x14" in
  let x15 := fresh "x15" in let x16 := fresh "x16" in let x17 := fresh "x17" in let x22 := fresh "x22" in let F := fresh "F" in let fc := fresh "fc" in let m := fresh "m" in
  let j0 := fresh "j0" in let j112 := fresh "j112" in let j512 := fresh "j512" in let j520 := fresh "j520" in
  let FRM := fresh "FRM" in let SAV := fresh "SAV" in let FAK := fresh "FAK" in let STK := fresh "STK" in let ZS := fresh "ZS" in let ST := fresh "ST" in
  let ZSH := fresh "ZSH" in let IN := fresh "IN" in let OUT := fresh "OUT" in let MI := fresh "MI" in let CPA := fresh "CPA" in let WM0 := fresh "WM0" in let HA := fresh "HA" in
  unfold arm_entry in HL;
  destruct HL as (x5 & x6 & x13 & x14 & x15 & x16 & x17 & x22 & F & fc & m & -> & ((j0 & j112 & j512 & j520 & FRM) & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0) & HA);
  unfold iframe_cells, islots in FRM; cbv zeta in FRM; unfold iin in IN; unfold iout in OUT; cbn [w_s w_c w_r] in *.

Ltac ifine RT AF X Σ m HA XO HS :=
  let MU := fresh "MU" in let WM := fresh "WM" in let AM := fresh "AM" in
  pose proof (munch_refl (ix_Wf X) m) as MU; pose proof (wmono_refl asegs m) as WM;
  assert (AM : forall m', munch (ix_Wf X) m m' -> wmono asegs m m' -> ART RT Σ m');
  [ let m' := fresh "m'" in let MU' := fresh "MU'" in let WM' := fresh "WM'" in
    intros m' MU' WM'; apply (ART_of_munch RT AF Σ m m' (ix_Wf X) (ix_lo X) HA); [ | exact MU' | exact WM' | ]
  | unfold ix_Wf in MU ].

Definition iframeJ (X : ictx) (r : iregs) (m : mem) : Prop :=
  exists v488 v504 j0 j112 j512 j520, rw_cells asegs m (ix_spb X) (islots (ix_L X) (ix_flush X) (ix_Fr X) r (wz (ir_ret r)) v488 v504 j0 j112 j512 j520).
Definition IMEMJ := IMEMg iframeJ.
Definition IMEMJ_intro := IMEMg_intro iframeJ.
Lemma IMEMJ_of_IMEM : forall X w m, IMEM X w m -> IMEMJ X w m.
Proof.
  intros X w m (HF & HR). split; [| exact HR]. destruct HF as (j0 & j112 & j512 & j520 & HF).
  exists (wz (Z.shiftr (il_As (ix_L X) + 108) 3)), (wz (Z.shiftr (il_As (ix_L X) + 56) 3)), j0, j112, j512, j520. exact HF.
Qed.

Section Head.
Variable RT : rt_sig.

Definition IHEAD (X : ictx) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x11 x12 x13 x14 x15 x16 x17 x22 x23 x26 F fc m,
    ms = MS (mkR (wz (il_As (ix_L X) + 8)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 (wz (il_As (ix_L X) + 56)) (ix_sp X) (wz (ix_spb X)) (wz (ix_Fr X))
                 x11 x12 x13 x14 x15 x16 x17 (wz (il_S (ix_L X))) (wz (ir_bits (w_r w))) (wz (ir_hold (w_r w)))
                 (wz SHB) x22 x23 (wz (shad (ix_Fr X))) (wz (ix_Fr X)) x26
                 (wz (ir_have (w_r w))) (wz (il_As (ix_L X) + 28)) (wz (ir_left (w_r w))) (wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB)) (wz (il_As (ix_L X) + 108)))
            F (wz PC_DISPATCH) fc None m (seg_rom asegs)
    /\ IMEMJ X w m /\ ART RT Σ m.

Lemma IHEAD_intro : forall X w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m,
  x1 = wz (il_As (ix_L X) + 8) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x7 = wz (il_As (ix_L X) + 56) -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (ix_Fr X) ->
  x18 = wz (il_S (ix_L X)) -> x19 = wz (ir_bits (w_r w)) -> x20 = wz (ir_hold (w_r w)) -> x21 = wz SHB -> x24 = wz (shad (ix_Fr X)) -> x25 = wz (ix_Fr X) ->
  x27 = wz (ir_have (w_r w)) -> x28 = wz (il_As (ix_L X) + 28) -> x29 = wz (ir_left (w_r w)) -> x30 = wz (Z.shiftr (il_As (ix_L X) + 8) 3 + SHB) -> x31 = wz (il_As (ix_L X) + 108) ->
  IMEMJ X w m -> ART RT Σ m ->
  IHEAD X w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (wz PC_DISPATCH) fc None m (seg_rom asegs)).
Proof. intros. subst. unfold IHEAD. do 15 eexists. split; [reflexivity| split; assumption]. Qed.

Lemma IHEAD_of_ILOOP : forall X w Σ x11 x12 x23 x26 ms, ILOOP RT X w Σ PC_DISPATCH x11 x12 x23 x26 ms -> IHEAD X w Σ ms.
Proof.
  intros X w Σ x11 x12 x23 x26 ms (x5 & x6 & x13 & x14 & x15 & x16 & x17 & x22 & F & fc & m & -> & HM & HA).
  unfold IHEAD. do 15 eexists. split; [reflexivity|]. split; [exact (IMEMJ_of_IMEM _ _ _ HM)| exact HA].
Qed.

Definition IPOSTJ (X : ictx) (Σ : rts RT) {A} (res : ares A) : machine_state -> Prop :=
  match res with
  | ARun _ w' => IHEAD X w' Σ
  | ALeave w' => ILEAVE RT X w' Σ
  | ARet rc w' => IRET RT X rc w' Σ
  end.
Lemma IPOSTJ_of_IPOST : forall X Σ A (res : ares A) ms, IPOST RT X Σ res ms -> IPOSTJ X Σ res ms.
Proof.
  intros X Σ A [a w'| w'| rc w'] ms H; cbn [IPOST IPOSTJ] in *; [| exact H| exact H].
  destruct H as (x11 & x12 & x23 & x26 & H). exact (IHEAD_of_ILOOP _ _ _ _ _ _ _ _ H).
Qed.
Definition arm_cpsJ (flush M PC : Z) (arm : AM unit) (cost : Z) : Prop := forall X w Σ PMc x11 x12 ms,
  fdfs_only PMc -> mat_stable PMc ->
  ix_flush X = flush -> arm_entry RT X w Σ PC x11 x12 ms -> ix_ok X -> IΣ RT X Σ -> WINV w -> ATY (w_s w) -> PATI X w -> is_mode (w_s w) = M ->
  cost <= rt_credit RT Σ ->
  cps asegs (ASTA RT Σ PMc (eq ms))
    (fun cf => exists Σ', za_same RT Σ Σ' cost /\ ASTA RT Σ' PMc (fun ms' => IPOSTJ X Σ' (arm w) ms' /\ PATI X (wof (arm w))) cf).

Lemma IΣ_same : forall X Σ Σ' cost, IΣ RT X Σ -> za_same RT Σ Σ' cost -> IΣ RT X Σ'.
Proof. intros X Σ Σ' cost (LV & FRS & SP0) (E1 & E2 & E3 & _). unfold IΣ. rewrite E1, E2, E3. split; [exact LV| split; [exact FRS| exact SP0]]. Qed.
Lemma za_same_trans : forall Σ1 Σ2 Σ3 a b, za_same RT Σ1 Σ2 a -> za_same RT Σ2 Σ3 b -> za_same RT Σ1 Σ3 (a + b).
Proof.
  intros Σ1 Σ2 Σ3 a b (E1 & E2 & E3 & C1) (F1 & F2 & F3 & C2). unfold za_same. rewrite F1, F2, F3, E1, E2, E3.
  split; [reflexivity| split; [reflexivity| split; [reflexivity| lia]]].
Qed.
Lemma za_same_le : forall Σ1 Σ2 a b, za_same RT Σ1 Σ2 a -> a <= b -> za_same RT Σ1 Σ2 b.
Proof. intros Σ1 Σ2 a b (E1 & E2 & E3 & C1) H. split; [exact E1| split; [exact E2| split; [exact E3| lia]]]. Qed.

Hypothesis AF : art_facts RT.

Lemma CP_low : forall X Σ (m : mem) x, ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> CP X x -> bv_unsigned (ix_sp X) <= x \/ x < ix_lo X.
Proof.
  intros X Σ m x XO (LV & FRS & SP0) HA [HC _]. pose proof (xo_stack _ XO) as XSt.
  apply (aclient_low' RT AF Σ m (ix_live X) (ix_cfr X) _ (ix_lo X) x HA); [lia| | | exact HC].
  - intros e He. rewrite LV. exact He.
  - intros e He. rewrite FRS. unfold ix_frames. right. exact He.
Qed.

Lemma CP_agree : forall X Σ (m0 m m' : mem) W, ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> agree_on (CP X) m0 m -> munch W m m' ->
  (forall lo hi x, In (lo, hi) W -> lo <= x < hi -> (ix_lo X <= x < bv_unsigned (ix_sp X)) \/ ~ outside (ix_W X) x) ->
  agree_on (CP X) m0 m'.
Proof.
  intros X Σ m0 m m' W XO HS HA AG MU HW. apply (agree_trans _ _ _ _ AG). apply (agree_of_munch _ _ _ _ MU). intros x CPx.
  destruct (outside_dec W x) as [O | (lo & hi & Hin & R)]; [exact O|]. exfalso.
  destruct (HW lo hi x Hin R) as [K | K]; [| exact (K (proj2 CPx))].
  destruct (CP_low X Σ m x XO HS HA CPx); lia.
Qed.

Lemma wclient_Wf : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ix_Wf X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). pose proof (xo_stack _ XO) as XSt. pose proof (xo_state _ XO) as XAs.
  destruct (xo_noch _ XO) as (p & k & INp & Hp1 & Hp2 & _). rewrite LV. unfold ix_Wf.
  apply wclient_cons; [| apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]].
  - intros x Hx. left. unfold USTACK_TOP. lia.
  - intros x Hx. right; right; left. exists (il_As (ix_L X)), ZI_SIZE. split; [exact (proj2 (proj2 (proj2 XAs)))| lia].
  - intros x Hx. right; right; left. exists p, k. split; [exact INp| lia].
Qed.
Lemma wclient_WfS : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ix_WfS X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO HS. pose proof HS as (LV & FRS & SP0). destruct (xo_sf _ XO) as (INf & F1 & F2). unfold ix_WfS.
  apply wclient_cons; [| exact (wclient_Wf X Σ XO HS)].
  intros x Hx. right; right; right; left. exists (ix_sf X), (ix_sk X). rewrite FRS. unfold ix_frames. split; [right; exact INf| lia].
Qed.

Lemma disjoint_from_intro : forall (W : list ivl) a n, (forall lo hi, In (lo, hi) W -> a + n <= lo \/ hi <= a) -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n H; cbn; [exact I|].
  split; [apply H; left; reflexivity| apply IH; intros lo' hi' Hin; apply H; right; exact Hin].
Qed.

Lemma IMEMg_slots : forall (fr fr' : ictx -> iregs -> mem -> Prop) X Σ w (m m' : mem) W,
  ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> (is_window_blk (w_s w) <> None -> ix_hasw X = true) ->
  0 <= ir_put (w_r w) <= Z.of_nat (length (ix_rest0 X)) ->
  IMEMg fr X w m -> munch W m m' -> wmono asegs m m' -> mem_inv asegs m' ->
  (forall lo hi, In (lo, hi) W -> ix_spb X <= lo /\ hi <= ix_spb X + 536) ->
  fr' X (w_r w) m' -> IMEMg fr' X w m'.
Proof.
  intros fr fr' X Σ w m m' W XO HS HA HW PR (HF & SAV & FAK & STK & [ZS ST] & ZSH & IN & OUT & MI & CPA & WM0) MU WM MI' HWW HF'.
  ix_open XO. pose proof HS as (LV & FRS & SP0). destruct XLay as (S0 & S8 & SLO & STOP & _). destruct XFr as (F0 & F32 & FLO & _).
  pose proof (shad_range (il_S (ix_L X)) ltac:(lia)) as SR. pose proof (shad_range (ix_Fr X) ltac:(lia)) as SRF. unfold SHB, K_HIGH_SHADOW_hi in SR, SRF.
  assert (D : forall a n, (a + n <= ix_spb X \/ ix_spb X + 536 <= a) -> disjoint_from W a n).
  { intros a n H. apply disjoint_from_intro. intros lo hi Hin. destruct (HWW lo hi Hin). lia. }
  refine (conj HF' (conj _ (conj _ (conj _ (conj (conj _ _) (conj _ (conj _ (conj _ (conj MI' (conj _ _)))))))))).
  - destruct SAV as [S1 (jg & S2)]. split.
    + eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. apply D. unfold isaved_cells, isaved_regs. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    + exists jg. eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. apply D. lia.
  - destruct FAK as (K1 & (hb & K2) & K3). split; [| split; [exists hb|]].
    + eapply rw_cells_transport; [exact K1| exact MU| exact WM|]. apply D. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    + eapply rw_cells_transport; [exact K2| exact MU| exact WM|]. apply D. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
    + eapply rw_cells_transport; [exact K3| exact MU| exact WM|]. apply D. unfold ifake_sh. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. lia.
  - eapply stk_transport_disjoint; [exact STK| exact MU| exact WM| apply D; lia].
  - eapply izs_munch; [exact ZS| exact MU| apply D; lia].
  - eapply IST_agree; [exact ST|]. intros a Ha. apply MU.
    assert (Ra : 0 <= a /\ a + 1 <= ix_spb X).
    { destruct Ha as [Ha|[NE Ha]]; [lia|]. pose proof (xo_win _ XO (HW NE)) as (W1 & _ & W3 & _). lia. }
    rewrite wa_unsigned by lia. eapply disjoint_outside; [apply (D a 1); lia| lia].
  - eapply zsh_munch; [exact ZSH| exact MU| apply D; lia].
  - unfold iin in *. eapply u8ro_transport; [exact IN| exact MU|]. rewrite av8_length, Z2Nat.id by lia. apply D. lia.
  - unfold iout in *. eapply u8arr_transport; [exact OUT| exact MU| exact WM|]. rewrite (Z_infl_defs.iout_bytes_length _ _ _ PR). apply D. lia.
  - eapply (CP_agree X Σ _ m m' W XO HS HA CPA MU). intros lo hi x Hin R. destruct (HWW lo hi Hin). left. lia.
  - eapply wmono_trans; [exact WM0| exact WM].
Qed.
End Head.

Ltac islia :=
  first [ exact I | lia | solve [ repeat (match goal with |- _ /\ _ => split end); first [ exact I | lia | zsepA | isep ] ] ].

Section RdSub.
Variable segs : list Segment.
Lemma rw_cells_read_subA : forall (m : mem) A cs k c (o n : nat) a,
  rw_cells segs m A cs -> cell_at cs k = Some c -> cell_wf c -> (o + n <= csize c)%nat -> a = wa (A + Z.of_nat k + Z.of_nat o) ->
  ov_read_bytes segs m a n = Some (firstn n (skipn o (cbytes c))).
Proof.
  intros m A cs k c o n a [[Hwf Hb] _] Hc Hcw Hon ->.
  destruct (cell_at_split _ _ _ c Hc) as (pre & post & E & Hsz & _). subst cs.
  apply cells_wf_app in Hwf. destruct Hwf as [Wpre _].
  rewrite cells_bytes_app in Hb. cbn [cells_bytes] in Hb.
  assert (LC : length (cbytes c) = csize c).
  { destruct c; cbn [cbytes csize cell_wf] in *; rewrite ?length_le8, ?length_le4, ?length_le2, ?length_le1; try reflexivity. exact Hcw. }
  replace (A + Z.of_nat k + Z.of_nat o) with (A + Z.of_nat (k + o)) by lia.
  rewrite (bytes_at_ov_read segs m A _ (k + o) n Hb).
  2:{ rewrite !length_app, LC, (cells_bytes_length pre Wpre). lia. }
  f_equal. rewrite <- Hsz, <- (cells_bytes_length pre Wpre).
  rewrite skipn_app. rewrite skipn_all2 by lia. cbn [app].
  replace (length (cells_bytes pre) + o - length (cells_bytes pre))%nat with o by lia.
  rewrite skipn_app, firstn_app. rewrite length_skipn, LC.
  replace (n - (csize c - o))%nat with 0%nat by lia. rewrite firstn_O, app_nil_r. reflexivity.
Qed.
End RdSub.
Ltac rd_subA H kn on nn :=
  lazymatch type of H with
  | rw_cells ?segs ?m ?A ?cs =>
      let c := eval cbv beta iota zeta delta [cell_at csize Nat.eqb Nat.ltb Nat.leb Nat.sub Nat.add] in (cell_at cs kn) in
      lazymatch c with
      | Some ?cc =>
          let k := eval vm_compute in (Z.of_nat kn + Z.of_nat on) in
          let RD := fresh "RD" in
          pose proof (rw_cells_read_subA segs m A cs kn cc on nn (wa (A + k)) H ltac:(cells_cbv; reflexivity) I ltac:(cbn; lia)
                        ltac:(f_equal; lia)) as RD;
          cbn [cbytes le4 le2 le8 firstn skipn Z_to_le_bytes] in RD
      end
  end.

Lemma isaved_munch : forall X W (m m' : mem), isaved X m -> munch W m m' -> wmono asegs m m' ->
  (forall lo hi, In (lo, hi) W -> hi <= ix_spb X + 536 \/ bv_unsigned (ix_sp X) <= lo) -> ix_spb X + 640 <= bv_unsigned (ix_sp X) -> isaved X m'.
Proof.
  intros X W m m' [S1 (jg & S2)] MU WM HW LE.
  assert (D : forall a n, ix_spb X + 536 <= a -> a + n <= bv_unsigned (ix_sp X) -> disjoint_from W a n).
  { intros a n H1 H2. apply disjoint_from_intro. intros lo hi Hin. destruct (HW lo hi Hin); lia. }
  split.
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM|].
    unfold isaved_cells, isaved_regs. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. apply D; lia.
  - exists jg. eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
    cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r. apply D; lia.
Qed.

Lemma ifake_munch : forall X W (m m' : mem), ifake X m -> munch W m m' -> wmono asegs m m' ->
  (forall lo hi, In (lo, hi) W -> (hi <= ix_Fr X \/ ix_Fr X + 64 <= lo) /\ (hi <= shad (ix_Fr X) \/ shad (ix_Fr X) + 8 <= lo)) -> ifake X m'.
Proof.
  intros X W m m' (K1 & (hb & K2) & K3) MU WM HW.
  assert (D : forall a n, ix_Fr X <= a -> a + n <= ix_Fr X + 64 -> disjoint_from W a n).
  { intros a n H1 H2. apply disjoint_from_intro. intros lo hi Hin. destruct (HW lo hi Hin) as [[|] _]; lia. }
  assert (D2 : disjoint_from W (shad (ix_Fr X)) 8).
  { apply disjoint_from_intro. intros lo hi Hin. destruct (HW lo hi Hin) as [_ [|]]; lia. }
  split; [| split; [exists hb|]].
  - eapply rw_cells_transport; [exact K1| exact MU| exact WM|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. apply D; lia.
  - eapply rw_cells_transport; [exact K2| exact MU| exact WM|]. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. apply D; lia.
  - eapply rw_cells_transport; [exact K3| exact MU| exact WM|]. unfold ifake_sh. cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]. exact D2.
Qed.

Ltac itr_groupsA MU WM :=
  lazymatch type of MU with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : isA ?I ?sg ma ?L ?s |- _ => apply (isA_munch I sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : isT ?sg ma ?L ?s |- _ => apply (isT_munch sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : ilens ?sg ma ?L ?s |- _ => apply (ilens_munch sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : iwork ?sg ma ?L ?s |- _ => apply (iwork_munch sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : icodes ?sg ma ?L ?s |- _ => apply (icodes_munch sg ma mb L s W) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : iwin ?sg ma ?L ?s |- _ => apply (iwin_munch sg ma mb L s W) in H;
          [ | exact MU
            | let NE := fresh "NEw" in intros NE;
              try (match goal with P : is_window_blk s <> None -> _ = true |- _ => let HW := fresh "HASW" in pose proof (P NE) as HW end);
              cbn [disjoint_from]; slia ]
      | H : izs ?I ?sg ma ?L ?c |- _ => apply (izs_munch I sg ma mb L W c) in H; [ | exact MU | cbn [disjoint_from]; slia ]
      | H : iin ma ?X |- _ => unfold iin in H; apply (u8ro_transport asegs W ma mb) in H; [ | exact MU | rewrite av8_length, Z2Nat.id by lia; cbn [disjoint_from]; slia ]; fold (iin mb X) in H
      | H : iout ma ?L ?rest0 ?c ?put |- _ => unfold iout in H; apply (u8arr_transport asegs W ma mb) in H;
          [ | exact MU | exact WM | rewrite Z_infl_defs.iout_bytes_length by lia; cbn [disjoint_from]; slia ]; fold (iout mb L rest0 c put) in H
      end
  end.

Section Apart.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.
Lemma ix_strm_apart : forall X Σ (m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m ->
  (il_S (ix_L X) + 112 <= il_NI (ix_L X) \/ il_NI (ix_L X) + arr_len (ix_input X) <= il_S (ix_L X))
  /\ (il_S (ix_L X) + 112 <= il_NO (ix_L X) \/ il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)) <= il_S (ix_L X)).
Proof using AF.
  intros X Σ m XO (LV & FRS & SP0) HA. destruct (xo_sf _ XO) as (INf & F1 & F2).
  assert (INf' : In (ix_sf X, ix_sk X) (rt_frames RT Σ)) by (rewrite FRS; right; exact INf).
  pose proof (af_frames_range RT AF Σ m _ _ HA INf') as (_ & _ & _ & FR).
  destruct (xo_nich _ XO) as (p & k & INp & P1 & P2 & _). destruct (xo_noch _ XO) as (q & l & INq & Q1 & Q2 & _).
  rewrite <- LV in INp, INq. pose proof (FR p k INp). pose proof (FR q l INq). split; lia.
Qed.

Lemma ix_fr_apart : forall X Σ (m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m ->
  (il_S (ix_L X) + 112 <= shad (ix_Fr X) \/ shad (ix_Fr X) + 8 <= il_S (ix_L X))
  /\ (il_As (ix_L X) + ZI_SIZE <= shad (ix_Fr X) \/ shad (ix_Fr X) + 8 <= il_As (ix_L X))
  /\ (forall p k, In (p, k) (ix_live X) -> p + k <= shad (ix_Fr X) \/ shad (ix_Fr X) + 8 <= p)
  /\ (forall p k, In (p, k) (ix_live X) -> ix_Fr X + 64 <= p \/ p + k <= ix_Fr X).
Proof using AF.
  intros X Σ m XO (LV & FRS & SP0) HA.
  assert (INF : In (ix_Fr X, 0%nat) (rt_frames RT Σ)) by (rewrite FRS; left; reflexivity).
  pose proof (af_fshadow_apart RT AF Σ m (ix_Fr X) 0 HA INF) as (S1 & S2). change (fs_size 0) with 64 in S1, S2.
  pose proof (xo_fr _ XO) as (F0 & F32 & _).
  rewrite (shad_add (ix_Fr X) 64) in S1, S2 by (clear - F32; Z.div_mod_to_equations; lia). change (64 / 8) with 8 in S1, S2.
  pose proof (af_frames_range RT AF Σ m (ix_Fr X) 0 HA INF) as (_ & _ & _ & FR). change (fs_size 0) with 64 in FR.
  destruct (xo_sf _ XO) as (INf & G1 & G2). pose proof (xo_state _ XO) as (_ & _ & _ & INs).
  rewrite LV in S1, FR.
  split; [| split; [| split]].
  - pose proof (S2 (ix_sf X) (ix_sk X) ltac:(rewrite FRS; right; exact INf)). pose proof (fs_size_nonneg (ix_sk X)). lia.
  - exact (S1 _ _ INs).
  - exact S1.
  - exact FR.
Qed.
End Apart.
