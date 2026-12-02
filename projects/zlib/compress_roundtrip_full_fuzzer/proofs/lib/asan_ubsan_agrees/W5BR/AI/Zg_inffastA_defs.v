(* [B14] g-residue            DEV transplant (                ) of the B stage copy onto the B 1.4 inflate keystone: pcs by        's               , the B home register permutation, the frame's junk slots, the field map. NOT BUILT; every hunk is reviewed. *)
(* W5BR twin (       ,           ;           s1 (a)):                    RENAME from                            md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(*                         (layer 2, the n = 0 port at B): A's n = 0 delta on this text (my A clone n6/v4        ->
   pkg-w5ad-a6-r2) merged into the B clone below by                    (BASE / THEIRS the two A clones, A -> B tokens
   normalised by                 ; OURS bx/w5bd/g3's B clone); conflicts resolved as noted in bx/w5bd/m3/<name>/.
   NOT tool output any more: the merged text is the source of record. *)
(* TWIN at zlib's DEFAULT allocator words, V class, at B (                                 , the B copy of                    , closed over      ): from                          md5                                 ; global table                    (1 hits); per-file table -. TOOL OUTPUT ONLY: edit the source or a table, never this text. *)
(* [N4a]                     c14 W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* [N4a]                     c14 W5A/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.v (md5                                 ), plain inflate tier re-pointed W5P/W5R -> W5N (9) *)
(* w5b-carry P4 (          ): W5B/A/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.v from cmpb:B/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_inffastA_defs.v, source md5                                 , moved md5                                  *)
(* reloc-p4cfb 682c658f759da09fa271d2de275cbe3f *)
(* [comment removed for export] *)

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
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Z_infl_c_tab.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_defs.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_infl_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5N.P.Zg_inffast_defs.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZProg.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.ZIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastModel.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastCtx.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastSafe.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.InffastMem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInffast17.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z.RefInffast_run.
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
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zlib_iface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.Zh_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dview.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_drep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZG_irep.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5B.A.ZA_ienv.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_dimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_iimgA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Z_infl_c_kitA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_defsA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.AI.Zg_infl_ifaceA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W Require RtImageB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Local Ltac OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib.Step.slia ::= OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A.ZG_dkit.slia_A_ZG_dkit. (* slia pin (        applier): winner A/ZG_dkit.v *)
Local Notation bsegs := RtImageB.rtb_psegs.



(* w5b-carry P4: the RT text's asegs notation dropped *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Import Zg_inffast_defs (ffsave, mkFS, fs_ra, fs_x8, fs_x9, fs_x18, fs_x19, fs_x20, fs_x21, fs_x22, fs_x23, fs_x24, fs_x25, fs_x26, fs_x27, FINV).

Definition PB_FF_LOOP : Z := 0xa9020.
Definition PB_FF_RECHK : Z := 0xa90a4.
Definition PB_FF_DOLEN : Z := 0xa90d0.
Definition PB_FF_LIT : Z := 0xa9168.
Definition PB_FF_COND : Z := 0xa919c.
Definition PB_FF_LEN : Z := 0xa91b0.
Definition PB_FF_DREF : Z := 0xa922c.
Definition PB_FF_DLOOK : Z := 0xa927c.
Definition PB_FF_DRECHK : Z := 0xa92ac.
Definition PB_FF_DODIST : Z := 0xa92d8.
Definition PB_FF_DIST : Z := 0xa936c.
Definition PB_FF_DTAIL : Z := 0xa93ec.
Definition PB_FF_WIN : Z := 0xa9440.
Definition PB_FF_OUT : Z := 0xa950c.
Definition PB_FF_W3 : Z := 0xa983c.
Definition PB_FF_W3T : Z := 0xa9950.
Definition PB_FF_BRK1 : Z := 0xa9b70.
Definition PB_FF_BRK2 : Z := 0xa9b98.
Definition PB_FF_BRK3 : Z := 0xa9d38.
Definition PB_FF_EXIT : Z := 0xa9bfc.
Definition PB_FF_TRAP : Z := 0xa9c90.
Definition FFB_FRAME : Z := 272.

Definition ff_spB (X : ictx) : Z := ix_spb X + -272.

Section Frame.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition ff_frame_cellsB (sv : ffsave) : list cell :=
  [C8 (wz (is_wsize s + is_wnext s)); C8 (wz (il_As L + 7160)); C8 (wz (is_whave s)); C8 (wz (il_NO L + x_beg xx));
   C8 (wz (win_addr L (is_window_blk s))); C8 (wz (x_dmask xx));
   C8 (wz (Z.shiftr (il_As L + 104) 3 + SHB)); C8 (wz (Z.shiftr (il_As L + 96) 3 + SHB)); C8 (wz (il_As L + 104)); C8 (wz (il_As L + 96));
   C8 (wz (Z.shiftr (il_S L + 32) 3 + SHB)); C8 (wz (il_S L + 32)); C8 (wz (Z.shiftr (il_S L + 24) 3 + SHB)); C8 (wz (il_S L + 24));
   C8 (wz (Z.shiftr (il_S L + 8) 3 + SHB)); C8 (wz (il_S L + 8)); C8 (wz (Z.shiftr (il_S L) 3 + SHB));
   C8 (wz (is_wsize s)); C8 (wz (is_wnext s)); C8 (wz 1); C8 (wz (x_lmask xx));
   C8 (fs_x27 sv); C8 (fs_x26 sv); C8 (fs_x25 sv); C8 (fs_x24 sv); C8 (fs_x23 sv); C8 (fs_x22 sv);
   C8 (fs_x21 sv); C8 (fs_x20 sv); C8 (fs_x19 sv); C8 (fs_x18 sv); C8 (fs_x9 sv); C8 (fs_x8 sv); C8 (fs_ra sv)].
End Frame.

Section States.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (F : bvmap 5 word) (fc : fcsr0).
Let L := ix_L X.
Let xx := ffx_of s c r.

Definition FFLB (f : ffs) (pc : Z) (x5 x6 x7 x10 x11 x14 x15 x24 x28 x29 x30 : word) (m : mem) : machine_state :=
  MS (mkR (wz 31) (wz (ff_spB X)) (ix_gp X) (ix_tp X) x5 x6 x7
          (wz (18446744073709551615 - cp_addr haII L (is_lencode s))) (wz (18446744073709551615 - cp_addr haII L (is_distcode s))) x10 x11 (wz (il_S L))
          (wz (il_NI L + f_in f)) x14 x15 (wz (il_NO L + x_end xx))
          (wz (cp_addr haII L (is_lencode s))) (wz (il_NI L + x_last xx)) (wz (il_NO L + f_out f)) (wz SHB)
          (wz 2) (wz (il_As L)) (wz 63) x24
          (wz (f_hold f)) (wz (f_bits f)) (wz (cp_addr haII L (is_distcode s))) x28 x29 x30 (wz (-1)))
     F (wz pc) fc None m (seg_rom bsegs).

Definition FFCB (f : ffs) (x5 x7 x10 x11 x14 x15 x19 x24 x28 x29 x30 : word) (m : mem) : machine_state :=
  MS (mkR (wz 31) (wz (ff_spB X)) (ix_gp X) (ix_tp X) x5 (wz (il_NO L + f_out f)) x7
          (wz (18446744073709551615 - cp_addr haII L (is_lencode s))) (wz (18446744073709551615 - cp_addr haII L (is_distcode s))) x10 x11 (wz (il_S L))
          (wz (il_NI L + f_in f)) x14 x15 (wz (il_NO L + x_end xx))
          (wz (cp_addr haII L (is_lencode s))) (wz (il_NI L + x_last xx)) x19 (wz SHB)
          (wz 2) (wz (il_As L)) (wz 63) x24
          (wz (f_hold f)) (wz (f_bits f)) (wz (cp_addr haII L (is_distcode s))) x28 x29 x30 (wz (-1)))
     F (wz PB_FF_COND) fc None m (seg_rom bsegs).

Definition FFXB (f : ffs) (x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 : word) (m : mem) : machine_state :=
  MS (mkR x1 (wz (ff_spB X)) (ix_gp X) (ix_tp X) x5 (wz (il_NO L + f_out f)) x7 x8 x9 x10 x11 (wz (il_S L))
          (wz (il_NI L + f_in f)) x14 x15 (wz (il_NO L + x_end xx)) x17 (wz (il_NI L + x_last xx)) x19 (wz SHB)
          x21 x22 x23 x24 (wz (f_hold f)) (wz (f_bits f)) x27 x28 x29 x30 x31)
     F (wz PB_FF_EXIT) fc None m (seg_rom bsegs).

Lemma FFLB_intro : forall f pc y5 y6 y7 y10 y11 y14 y15 y24 y28 y29 y30
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m,
  x5 = y5 -> x6 = y6 -> x7 = y7 -> x10 = y10 -> x11 = y11 -> x14 = y14 -> x15 = y15 -> x24 = y24 -> x28 = y28 -> x29 = y29 -> x30 = y30 ->
  x1 = wz 31 -> x2 = wz (ff_spB X) -> x3 = ix_gp X -> x4 = ix_tp X ->
  x8 = wz (18446744073709551615 - cp_addr haII L (is_lencode s)) -> x9 = wz (18446744073709551615 - cp_addr haII L (is_distcode s)) -> x12 = wz (il_S L) ->
  x13 = wz (il_NI L + f_in f) -> x16 = wz (il_NO L + x_end xx) -> x17 = wz (cp_addr haII L (is_lencode s)) -> x18 = wz (il_NI L + x_last xx) ->
  x19 = wz (il_NO L + f_out f) -> x20 = wz SHB -> x21 = wz 2 -> x22 = wz (il_As L) -> x23 = wz 63 ->
  x25 = wz (f_hold f) -> x26 = wz (f_bits f) -> x27 = wz (cp_addr haII L (is_distcode s)) -> x31 = wz (-1) ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bsegs)
  = FFLB f pc y5 y6 y7 y10 y11 y14 y15 y24 y28 y29 y30 m.
Proof. intros. subst. reflexivity. Qed.

Lemma FFCB_intro : forall f y5 y7 y10 y11 y14 y15 y19 y24 y28 y29 y30
    x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 pc m,
  x5 = y5 -> x7 = y7 -> x10 = y10 -> x11 = y11 -> x14 = y14 -> x15 = y15 -> x19 = y19 -> x24 = y24 -> x28 = y28 -> x29 = y29 -> x30 = y30 ->
  x1 = wz 31 -> x2 = wz (ff_spB X) -> x3 = ix_gp X -> x4 = ix_tp X -> x6 = wz (il_NO L + f_out f) ->
  x8 = wz (18446744073709551615 - cp_addr haII L (is_lencode s)) -> x9 = wz (18446744073709551615 - cp_addr haII L (is_distcode s)) -> x12 = wz (il_S L) ->
  x13 = wz (il_NI L + f_in f) -> x16 = wz (il_NO L + x_end xx) -> x17 = wz (cp_addr haII L (is_lencode s)) -> x18 = wz (il_NI L + x_last xx) ->
  x20 = wz SHB -> x21 = wz 2 -> x22 = wz (il_As L) -> x23 = wz 63 ->
  x25 = wz (f_hold f) -> x26 = wz (f_bits f) -> x27 = wz (cp_addr haII L (is_distcode s)) -> x31 = wz (-1) -> pc = PB_FF_COND ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bsegs)
  = FFCB f y5 y7 y10 y11 y14 y15 y19 y24 y28 y29 y30 m.
Proof. intros. subst. reflexivity. Qed.

Lemma FFXB_intro : forall f x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 pc m,
  x2 = wz (ff_spB X) -> x3 = ix_gp X -> x4 = ix_tp X -> x6 = wz (il_NO L + f_out f) -> x12 = wz (il_S L) ->
  x13 = wz (il_NI L + f_in f) -> x16 = wz (il_NO L + x_end xx) -> x18 = wz (il_NI L + x_last xx) -> x20 = wz SHB ->
  x25 = wz (f_hold f) -> x26 = wz (f_bits f) -> pc = PB_FF_EXIT ->
  MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (wz pc) fc None m (seg_rom bsegs)
  = FFXB f x1 x5 x7 x8 x9 x10 x11 x14 x15 x17 x19 x21 x22 x23 x24 x27 x28 x29 x30 x31 m.
Proof. intros. subst. reflexivity. Qed.
End States.

Section Mem.
Variables (X : ictx) (s : inflate_state) (c : icall) (r : iregs) (sv : ffsave).

Definition FFMsBg (s1 : inflate_state) (c1 : icall) (me : mem) : Prop :=
  rw_cells bsegs me (ff_spB X) (ff_frame_cellsB X s c r sv)
  /\ isA haII bsegs me (ix_L X) s1 /\ isT bsegs me (ix_L X) s /\ izs haII bsegs me (ix_L X) c1
  /\ icodes bsegs me (ix_L X) s /\ iwin bsegs me (ix_L X) s /\ iin me X
  /\ iarrs s /\ ilay_okA haII (ix_L X) s
  /\ zsh bsegs me (il_S (ix_L X)) 14.
Definition FFMsB := FFMsBg s c.

Definition FOUTB (ob : arr) (out : Z) (m : mem) : Prop :=
  u8arr bsegs m (il_NO (ix_L X)) (Z_infl_defs.iout_bytes (ix_rest0 X) (icset_outbuf c ob) out).

Definition FFMBg (s1 : inflate_state) (c1 : icall) (f : ffs) (m : mem) : Prop :=
  FFMsBg s1 c1 m /\ FOUTB (f_ob f) (f_out f) m /\ mem_inv bsegs m.
Definition FFMB := FFMBg s c.

Definition FSTATB (m : mem) : Prop :=
  iframeK X r m /\ isaved X m /\ ifake X m /\ stk bsegs m (ix_lo X) (ff_spB X)
  /\ ilens bsegs m (ix_L X) s /\ iwork bsegs m (ix_L X) s.
End Mem.

Definition ffWlB (X : ictx) : list ivl := [(il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X)))].
Definition ffWbB (X : ictx) : list ivl :=
  [(il_NO (ix_L X), il_NO (ix_L X) + Z.of_nat (length (ix_rest0 X))); (il_S (ix_L X) + 48, il_S (ix_L X) + 56); (il_As (ix_L X) + 8, il_As (ix_L X) + 12)].

Lemma ffWlB_sub_WbB : forall X, sub_fp (ffWlB X) (ffWbB X).
Proof. intros X x. unfold ffWlB, ffWbB. cbn [outside]. intros (A & _). split; [exact A| exact I]. Qed.
Lemma ffWbB_sub_WA : forall X, sub_fp (ffWbB X) (ffWA X).
Proof. intros X x. unfold ffWbB, ffWA. cbn [outside]. intros (A & B & C & D & _). repeat split; try exact I; lia. Qed.

Section Rt.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma wclient_ffWA : forall X Σ, ix_ok X -> IΣ RT X Σ -> wclient (ffWA X) (rt_live RT Σ) (rt_frames RT Σ) (ix_lo X).
Proof.
  intros X Σ XO (LV & FRS & SP0). ix_open XO. destruct XLay as (S0 & S8 & SLO & STOP & _). unfold ffWA.
  apply wclient_cons; [| apply wclient_cons; [| apply wclient_cons; [| apply wclient_cons; [| apply wclient_nil]]]]; intros x Hx.
  - left. unfold USTACK_TOP. lia.
  - right; right; right; left. destruct (xo_sf _ XO) as (INf & F1 & F2). exists (ix_sf X), (ix_sk X). split; [rewrite FRS; right; exact INf| lia].
  - right; right; left. exists (il_As (ix_L X)), ZI_SIZE. split; [rewrite LV; exact (proj2 (proj2 (proj2 XAs)))| lia].
  - (* n = 0: the room's home is a live chunk or a caller's frame slot *)
    destruct (xo_noch _ XO) as (p & k & [INp | ((fq & kq & INfq & FQ1 & FQ2) & _ & _)] & P1 & P2 & _).
    + right; right; left. exists p, k. split; [rewrite LV; exact INp| lia].
    + right; right; right; left. exists fq, kq. split; [rewrite FRS; right; exact INfq| lia].
Qed.

Lemma ART_ffWA : forall X Σ (m m' : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ m -> munch (ffWA X) m m' -> wmono bsegs m m' -> ART RT Σ m'.
Proof.
  intros X Σ m m' XO HS HA MU WM. apply (ART_of_munch RT AF Σ m m' (ffWA X) (ix_lo X) HA); [| exact MU| exact WM|].
  - destruct HS as (_ & _ & SP0). pose proof (xo_stack _ XO). lia.
  - apply wclient_ffWA; assumption.
Qed.

Lemma ART_of_ffWlB : forall X Σ (me m : mem), ix_ok X -> IΣ RT X Σ -> ART RT Σ me -> munch (ffWlB X) me m -> wmono bsegs me m -> ART RT Σ m.
Proof.
  intros X Σ me m XO HS HA MU WM. apply (ART_ffWA X Σ me m XO HS HA); [| exact WM].
  eapply munch_weaken; [| exact MU]. intros x Hx. apply ffWlB_sub_WbB. apply ffWbB_sub_WA. exact Hx.
Qed.
End Rt.
