(** * GzDA.Hf_kit: deflate_huff's machine frame and continuation shapes (row 5)
(* reloc_lits: moved to the unpatched link (             ) *)
(* reloc_lits: moved to the unpatched link (zl14-85kb) *)
(* reloc_lits: moved to the unpatched link (0004-plain) *)
(* reloc_lits: moved to the unpatched link (inv3) *)

    deflate_huff at 0x19ba0 saves ra and s0..s8 in an 80-byte frame (as deflate() does) and keeps s0 = s,
    s1 = flush, s4 = 0xffffffff, s5 = s + 5888 (sym_buf's cell), s6 = s + 212 (dyn_ltree) through its loop
    ([hufR]); s2, s3, s7 are the inlined flush_pending's scratch, and s8..s11 are not touched (1.4: s8 is no longer saved; the frame's bottom slot is junk j0).  The shapes
    follow the kit's deflate_fast ([P.Zg_fast_kit]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_tr_rod.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_HUFF_AOUT : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x4c)%Z).
Definition Z_HUFF_HEAD : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x58)%Z).
Definition Z_HUFF_LIT : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x70)%Z).
Definition Z_HUFF_FBA : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x104)%Z).
Definition Z_HUFF_TAIL : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x1c0)%Z).
Definition Z_HUFF_FBB : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x1d0)%Z).
Definition Z_HUFF_SYMC : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x1f0)%Z).
Definition Z_HUFF_FBC : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x1f8)%Z).
Definition Z_HUFF_FINB : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x2ac)%Z).
Definition Z_HUFF_FINC : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x374)%Z).
Definition Z_HUFF_EPI : Z := (symaddr (Symbols.Plain.s_deflate_huff + 0x384)%Z).

Definition huff_frame (j0 : list byte) (r : sregs) : list cell :=
  [CB 8 j0; C8 (r_s7 r); C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition hufR (L : dlay) (flush : Z) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x23 x24 x28 x29 x30 x31 : word)
    : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz flush) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz 4294967295) (wz (dl_As L + 5888)) (wz (dl_As L + 212)) x23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) x28 x29 x30 x31.

Definition HINV (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (me : mem) (X : deflate_state) (m : mem) : Prop :=
  DREP m L X /\ dout m L rest0 (ds_strm X) /\ Box (length (cs_out_rev (ds_strm X)) <= length rest0)%nat
  /\ (exists j0, rw_cells psegs m (bv_unsigned (r_sp r) + -80) (huff_frame j0 r))
  /\ stk psegs m lo (bv_unsigned (r_sp r) + -80)
  /\ munch (slow_W L rest0 lo r) me m /\ wmono psegs me m /\ mem_inv psegs m.

(** the loop's points, the fixed registers held *)
Definition HK (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINV L rest0 lo r me X m' ->
    evt psegs Q (MS (hufR L flush r y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 (r_s8 r) y28 y29 y30 y31) F (wz pc) fc None m' (seg_rom psegs)).

(** the in-loop flush site: a0 holds the new strstart *)
Definition HKA (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINV L rest0 lo r me X m' ->
    evt psegs Q (MS (hufR L flush r y1 y5 y6 y7 (wz (ds_strstart X)) y11 y12 y13 y14 y15 y16 y17 y18 y19 y23 (r_s8 r) y28 y29 y30 y31)
                    F (wz Z_HUFF_FBA) fc None m' (seg_rom psegs)).

(** after the tail's flush blocks: s0 and the frame only *)
Definition HKs (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (pc : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINV L rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) y5 y6 y7 (wz (dl_As L)) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz pc) fc None m' (seg_rom psegs)).

(** the epilogue, a0 = the block state's code *)
Definition HKret (L : dlay) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (code : Z) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y28 y29 y30 y31 : word) (m' : mem),
    HINV L rest0 lo r me X m' ->
    evt psegs Q (MS (mkR y1 (wz (bv_unsigned (r_sp r) + -80)) (r_gp r) (r_tp r) y5 y6 y7 y8 y9 (wz code) y11 y12 y13 y14 y15 y16 y17 y18 y19
                          y20 y21 y22 y23 (r_s8 r) (r_s9 r) (r_s10 r) (r_s11 r) y28 y29 y30 y31)
                     F (wz Z_HUFF_EPI) fc None m' (seg_rom psegs)).

Section KIT.
Variables (L : dlay) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : slow_ctx L inp rest0 lo r me.

Lemma huff_epi : forall (dF : deflate_state) (code : Z), HKret L rest0 lo r F fc me (slow_post_gen r F fc L dF code inp rest0 lo me) code dF.
Proof.
  intros dF code. unfold HKret. intros until m'. intros (DR & DOUT & _ & [j0 FR] & STK & MU & WM & MI). unfold huff_frame in FR. unfold Z_HUFF_EPI.
  pose proof (slow_din L inp rest0 lo r me CTX m' MU) as DIN. unfold slow_W in MU.
  pose proof (sc_lo _ _ _ _ _ _ CTX) as LOsp. unfold Z_SLOW_STACK in LOsp.
  do 11 zs. (* 1.4: no ld s8 *)
  release_frame FR STK (bv_unsigned (r_sp r)).
  apply evt_done. unfold slow_post_gen. do 14 eexists. exists m'.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact STK|].
  split; [exact DR|]. split; [exact DIN| exact DOUT].
Qed.
End KIT.
