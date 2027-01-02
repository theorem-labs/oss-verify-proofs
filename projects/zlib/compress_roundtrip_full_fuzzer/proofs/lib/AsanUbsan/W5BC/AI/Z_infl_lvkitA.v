(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                         md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* For each allocator (W5BC/ZAllocator.v). *)
(* [N4a]                     c14
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_lvkitA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* [N4a]                     c14
  W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_lvkitA.v (md5
  ), plain inflate tier re-pointed W5P/W5R -> W5N (5) *)
(* w5b-carry P4 (          ):
  W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_lvkitA.v from
  cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.AsanUbsan.W5BC.AI.Z_infl_lvkitA.v, source md5
  , moved md5                                  *)
(* reloc-p4cfb c82d83f80c2f377227ff725e1897572e *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.W5N.P.Z_infl_leave.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.P.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZChecksum.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.AdlerModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.Inflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeTY.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateArmLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflateSafeS2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.Z.RefInflateSafeOK3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefInflate_runA.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_adler32.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5A.A.ZG_irep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.ZA_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Z_dimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_iimgA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.B.Z_bkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.AI.Z_infl_c_kitA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.Lib.Fcsr0.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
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
Local Notation wz := (Z_to_bv 64).
Notation lv_w := Z_infl_leave.lv_w.
Notation iout_byte := Z_infl_defs2.iout_bytes_nth.

Definition PC_LV_WIN : Z := 0xa6648.
Definition PC_LV_CALL : Z := 0xa664c.
Definition PC_LV_BACK : Z := 0xa6670.
Definition PC_LV_TAIL : Z := 0xa66cc.
Definition ZA_ADLER32_RA : Z := 0xa6528.
Definition PC_LV_J : Z := 0xa656c.
Definition ZA_UPDATEWINDOW : Z := 0xa74f8.   (* [B14]          1.4 B updatewindow (                      ; W5B/A Z_updwA l.75);         was a dry-map value *)

Section States.
Context {ALLOC : allocator}.
Variable RT : rt_sig.

Definition IMEMT (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (m : mem) : Prop :=
  iframeL X (w_r w) m
  /\ isaved X m /\ ifake X m
  /\ stk bsegs m (ix_lo X) (ix_spb X)
  /\ IREP haII bsegs m L' (w_s w) (w_c w) /\ zsh bsegs m (il_S L') 14
  /\ iin m X
  /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
  /\ mem_inv bsegs m /\ agree_on K (ix_m0 X) m /\ wmono bsegs (ix_m0 X) m.

Definition IMEMFA (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (m : mem) : Prop :=
  stk bsegs m (ix_lo X) (bv_unsigned (ix_sp X))
  /\ IREP haII bsegs m L' (w_s w) (w_c w) /\ zsh bsegs m (il_S L') 14
  /\ iin m X /\ iout m (ix_L X) (ix_rest0 X) (w_c w) (ir_put (w_r w))
  /\ mem_inv bsegs m /\ agree_on K (ix_m0 X) m /\ wmono bsegs (ix_m0 X) m.

Definition ILVA (X : ictx) (w : iw) (Σ : rts RT) (pc : Z) (x10 x12 : word) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x11 x13 x14 x15 x16 x25 x22 x28 x29 x30 x31 F (fc : fcsr0) m,
    ms = MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10
                 x11 x12 x13 x14 x15 x16 (wz (ir_have (w_r w))) (wz (il_S (ix_L X))) (wz (ix_flush X)) (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz SHB) x22 (wz (ir_hold (w_r w))) (wz (shad (ix_Fr X))) x25 (wz (ir_ret (w_r w))) (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz pc) fc None m (seg_rom bsegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVA_intro : forall X w Σ pc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F (fc : fcsr0) m,
  x1 = wz (ix_Fr X) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x17 = wz (ir_have (w_r w)) -> x18 = wz (il_S (ix_L X)) -> x19 = wz (ix_flush X) -> x24 = wz (shad (ix_Fr X)) -> x20 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x26 = wz (ir_ret (w_r w)) -> x23 = wz (ir_hold (w_r w)) -> x21 = wz SHB -> x27 = wz (ix_Fr X) ->
  IMEML X w m -> ART RT Σ m ->
  ILVA X w Σ pc x10 x12 (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F (wz pc) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILVA. do 17 eexists. split; [reflexivity| split; assumption]. Qed.

(* [B14]                     x13 (a3) is FREE at 1.4 B: st + 28 on the no-check exits (                     ), strm + 96 on the check path (                     ); a3 is dead from PC_LV_J on (                     ) *)
Definition ILVJ (X : ictx) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x19 x25 x22 x28 x29 x30 x31 F (fc : fcsr0) m,
    ms = MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10
                 x11 x12 x13 x14 x15 x16 (wz (ir_have (w_r w))) (wz (il_S (ix_L X))) x19 (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz SHB) x22 (wz (ir_hold (w_r w))) (wz (shad (ix_Fr X))) x25 (wz (ir_ret (w_r w))) (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz PC_LV_J) fc None m (seg_rom bsegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVJ_intro : forall X w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F (fc : fcsr0) m,
  x1 = wz (ix_Fr X) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x17 = wz (ir_have (w_r w)) -> x18 = wz (il_S (ix_L X)) -> x24 = wz (shad (ix_Fr X)) ->
  x20 = wz (ir_out (w_r w) - ir_left (w_r w)) -> x26 = wz (ir_ret (w_r w)) -> x23 = wz (ir_hold (w_r w)) -> x21 = wz SHB -> x27 = wz (ix_Fr X) ->
  IMEML X w m -> ART RT Σ m ->
  ILVJ X w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (wz PC_LV_J) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILVJ. do 20 eexists. split; [reflexivity| split; assumption]. Qed.

Definition ILTA (X : ictx) (L' : ilay) (K : Z -> Prop) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x20 x21 x25 x23 x22 x28 x29 x30 x31 F (fc : fcsr0) m,
    ms = MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10
                 x11 x12 x13 x14 x15 x16 (wz (ir_have (w_r w))) (wz (il_S (ix_L X))) (wz (ix_flush X)) x20
                 x21 x22 x23 (wz (shad (ix_Fr X))) x25 (wz (ir_ret (w_r w))) (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz PC_LV_TAIL) fc None m (seg_rom bsegs)
    /\ IMEMT X L' K w m /\ ART RT Σ m.

Lemma ILTA_intro : forall X L' K w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F (fc : fcsr0) m,
  x1 = wz (ix_Fr X) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x17 = wz (ir_have (w_r w)) -> x18 = wz (il_S (ix_L X)) -> x19 = wz (ix_flush X) -> x24 = wz (shad (ix_Fr X)) ->
  x26 = wz (ir_ret (w_r w)) -> x27 = wz (ix_Fr X) ->
  IMEMT X L' K w m -> ART RT Σ m ->
  ILTA X L' K w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                    F (wz PC_LV_TAIL) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILTA. do 22 eexists. split; [reflexivity| split; assumption]. Qed.

Definition IRETT (X : ictx) (L' : ilay) (K : Z -> Prop) (rc : Z) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x25 x23 x22 x28 x29 x30 x31 F (fc : fcsr0) m,
    ms = MS (mkR (wz (ix_Fr X)) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) x10
                 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 (wz (shad (ix_Fr X))) x25 (wz rc)
                 (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz PC_EPILOGUE) fc None m (seg_rom bsegs)
    /\ IMEMT X L' K w m /\ ART RT Σ m.

Lemma IRETT_intro : forall X L' K rc w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F (fc : fcsr0) m,
  x1 = wz (ix_Fr X) -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) ->
  x24 = wz (shad (ix_Fr X)) -> x26 = wz rc -> x27 = wz (ix_Fr X) ->
  IMEMT X L' K w m -> ART RT Σ m ->
  IRETT X L' K rc w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (wz PC_EPILOGUE) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold IRETT. do 25 eexists. split; [reflexivity| split; assumption]. Qed.

Lemma IRETT_of_IRET : forall X rc w Σ ms, IRET RT X rc w Σ ms -> IRETT X (ix_L X) (CP X) rc w Σ ms.
Proof.
  intros X rc w Σ ms (x5 & x6 & x7 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18 & x19 & x20 & x25 & x23 & x22 & x28 & x29 & x30 & x31 & F & fc & m & E & HM & HA & _).
  unfold IRETT. do 25 eexists. split; [exact E| split; [exact HM| exact HA]].
Qed.

(* [B14]                     at 1.4 B the window call saves have in s5 (                   /                   ), SHB's home: so ILVC has x21 = have and x25 free, and ILTA / IRETT leave x21 free (the tail and the epilogue never read SHB) *)
Definition ILVC (X : ictx) (w : iw) (Σ : rts RT) : machine_state -> Prop :=
  fun ms => exists x5 x6 x7 x13 x14 x15 x16 x22 x25 x28 x29 x30 x31 F (fc : fcsr0) m,
    ms = MS (mkR (wz PC_LV_BACK) (wz (ix_spb X)) (ix_gp X) (ix_tp X) x5 x6 x7 (ix_sp X) (wz (ix_spb X)) (wz (il_S (ix_L X)))
                 (wz (il_NO (ix_L X) + ir_put (w_r w))) (wz (ir_out (w_r w) - ir_left (w_r w))) x13 x14 x15 x16 (wz (ir_have (w_r w))) (wz (il_S (ix_L X)))
                 (wz (ix_flush X)) (wz (ir_out (w_r w) - ir_left (w_r w)))
                 (wz (ir_have (w_r w))) x22 (wz (ir_hold (w_r w))) (wz (shad (ix_Fr X))) x25
                 (wz (ir_ret (w_r w))) (wz (ix_Fr X)) x28 x29 x30 x31)
            F (wz ZA_UPDATEWINDOW) fc None m (seg_rom bsegs)
    /\ IMEML X w m /\ ART RT Σ m.

Lemma ILVC_intro : forall X w Σ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x24 x20 x26 x25 x23 x21 x22 x27 x28 x29 x30 x31 F (fc : fcsr0) m,
  x1 = wz PC_LV_BACK -> x2 = wz (ix_spb X) -> x3 = ix_gp X -> x4 = ix_tp X -> x8 = ix_sp X -> x9 = wz (ix_spb X) -> x10 = wz (il_S (ix_L X)) ->
  x11 = wz (il_NO (ix_L X) + ir_put (w_r w)) -> x12 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x17 = wz (ir_have (w_r w)) -> x18 = wz (il_S (ix_L X)) -> x19 = wz (ix_flush X) -> x24 = wz (shad (ix_Fr X)) -> x20 = wz (ir_out (w_r w) - ir_left (w_r w)) ->
  x26 = wz (ir_ret (w_r w)) -> x23 = wz (ir_hold (w_r w)) -> x21 = wz (ir_have (w_r w)) -> x27 = wz (ix_Fr X) ->
  IMEML X w m -> ART RT Σ m ->
  ILVC X w Σ (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                 F (wz ZA_UPDATEWINDOW) fc None m (seg_rom bsegs)).
Proof. intros. subst. unfold ILVC. do 16 eexists. split; [reflexivity| split; assumption]. Qed.
End States.

Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_halts.Lib.Step.slia ::= islia.

Ltac lvW_cases := let lo := fresh "lo" in let hi := fresh "hi" in let Hin := fresh "Hin" in
  intros lo hi Hin; cbn [In] in Hin; repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-|]); [ .. | destruct Hin ].

(* [N6a]         P4                    the both lineage's lv_close_imeml at the exact leave frame (the        hybrid
   step, r0 := the registers with the frame's next, is withdrawn with the hybrid frame; Z_infl_defsA iframeL) *)
Ltac lv_close_imeml RT AF m c :=
  lazymatch goal with |- IMEML ?X _ ?m1 =>
  lazymatch goal with HS : IΣ RT X ?Σ, XO : ix_ok X, HA : ART RT _ m, MU : munch _ m m1, WM : wmono bsegs m m1 |- _ =>
  ma_close_common RT AF X Σ m m1 MU WM XO HS HA IMEML_intro
    ltac:(idtac; lazymatch goal with FRM : rw_cells bsegs m1 (ix_spb X) _ |- _ => do 10 eexists; unfold islots; cbv zeta; ired; close_cells FRM end)
  end end.
